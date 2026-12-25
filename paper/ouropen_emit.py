"""Zero-dependency value emitter for standalone `compute.py` scripts.

Collects verified computed numbers, number words, ordered ratios, and
LaTeX table rows and writes canonical `numbers.json`.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
import json
import os
from pathlib import Path
import re
from types import MappingProxyType
from typing import Any, Callable

_KEY_RE = re.compile(r'^[A-Za-z][A-Za-z0-9_.-]{0,79}$')
_DEFAULT_OUT = Path(__file__).resolve().parent / 'numbers.json'
_SAVE_CALLBACK: Callable[[str], Path] | None = None


def _install_save_callback(cb: Callable[[str], Path]) -> None:
    """Write-once save callback hook."""
    global _SAVE_CALLBACK
    if _SAVE_CALLBACK is not None:
        raise RuntimeError('save callback already installed')
    _SAVE_CALLBACK = cb

_ONES = (
    'zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight',
    'nine', 'ten', 'eleven', 'twelve', 'thirteen', 'fourteen', 'fifteen',
    'sixteen', 'seventeen', 'eighteen', 'nineteen',
)
_TENS = (
    '', '', 'twenty', 'thirty', 'forty', 'fifty', 'sixty', 'seventy',
    'eighty', 'ninety',
)


def int_to_english(n: int) -> str:
    """Convert an integer in [-999_999, 999_999] to plain English words."""
    if not isinstance(n, int) or isinstance(n, bool):
        raise TypeError(f'expected int, got {type(n).__name__}')
    if n < 0:
        return 'minus ' + int_to_english(-n)
    if n < 20:
        return _ONES[n]
    if n < 100:
        tens, rem = divmod(n, 10)
        return _TENS[tens] if rem == 0 else f'{_TENS[tens]}-{_ONES[rem]}'
    if n < 1000:
        hundreds, rem = divmod(n, 100)
        head = f'{_ONES[hundreds]} hundred'
        return head if rem == 0 else f'{head} {int_to_english(rem)}'
    if n < 1_000_000:
        thousands, rem = divmod(n, 1000)
        head = f'{int_to_english(thousands)} thousand'
        return head if rem == 0 else f'{head} {int_to_english(rem)}'
    raise ValueError(f'int_to_english out of range: {n}')


def format_tex_int(n: int) -> str:
    """Format an integer with LaTeX non-breaking thin/comma grouping."""
    sign = '-' if n < 0 else ''
    digits = str(abs(n))
    if len(digits) <= 4:
        return sign + digits
    groups = []
    while digits:
        groups.append(digits[-3:])
        digits = digits[:-3]
    return sign + '{,}'.join(reversed(groups))


def format_tex_value(value: Any, fmt: str | None = None) -> str:
    """Format a Python numeric or string value cleanly for LaTeX output."""
    if isinstance(value, bool):
        raise TypeError('boolean values must be formatted explicitly')
    if fmt is not None:
        return format(value, fmt)
    if isinstance(value, int):
        return format_tex_int(value)
    if isinstance(value, Fraction):
        if value.denominator == 1:
            return format_tex_int(value.numerator)
        return f'{format_tex_int(value.numerator)}/{format_tex_int(value.denominator)}'
    if isinstance(value, float):
        return f'{value:g}'
    return str(value)


class Emitter:
    """Collects verified computed values and writes canonical `numbers.json`."""

    __slots__ = ('_out_path', '_values', '_tables', '_checks')

    def __init__(self, out_path: str | Path | None = None) -> None:
        if _SAVE_CALLBACK is not None:
            self._out_path: Path | None = None
        else:
            target = out_path or _DEFAULT_OUT
            self._out_path = Path(target)
        self._values: dict[str, dict[str, Any]] = {}
        self._tables: dict[str, str] = {}
        self._checks: list[dict[str, Any]] = []

    @property
    def values(self) -> MappingProxyType[str, MappingProxyType[str, Any]]:
        """Deep read-only view of emitted values (prevents top-level & inner dict mutation)."""
        return MappingProxyType({k: MappingProxyType(v) for k, v in self._values.items()})

    @property
    def tables(self) -> MappingProxyType[str, str]:
        """Read-only view of emitted tables (prevents direct dictionary mutation)."""
        return MappingProxyType(self._tables)

    @property
    def checks(self) -> tuple[MappingProxyType[str, Any], ...]:
        """Deep read-only view of recorded assertions."""
        return tuple(MappingProxyType(c) for c in self._checks)

    def _validate_key(self, key: str) -> str:
        if not isinstance(key, str) or not _KEY_RE.match(key):
            raise ValueError(
                f'invalid emitter key {key!r}: must match {_KEY_RE.pattern}'
            )
        if key in self._values:
            raise ValueError(f'duplicate emitter value key: {key!r}')
        return key

    def emit(
        self,
        key: str,
        value: Any,
        *,
        tex: str | None = None,
        fmt: str | None = None,
        word: str | None = None,
        ratio: tuple[int, int] | None = None,
        ratio_sep: str = ' of ',
        note: str = '',
        auxiliary: bool = False,
    ) -> Any:
        """Register one computed value under `key` and return `value`."""
        k = self._validate_key(key)
        rendered_tex = tex if tex is not None else format_tex_value(value, fmt)
        plain = str(value)
        rendered_word = word
        if rendered_word is None and isinstance(value, int) and not isinstance(value, bool):
            if -999_999 <= value <= 999_999:
                rendered_word = int_to_english(value)
        rendered_ratio = None
        if ratio is not None:
            num, den = int(ratio[0]), int(ratio[1])
            rendered_ratio = f'{format_tex_int(num)}{ratio_sep}{format_tex_int(den)}'
        self._values[k] = {
            'key': k,
            'raw': plain,
            'tex': rendered_tex,
            'word': rendered_word,
            'ratio': rendered_ratio,
            'note': note,
            'auxiliary': bool(auxiliary),
        }
        return value

    def emit_ratio(
        self,
        key: str,
        numerator: int,
        denominator: int,
        *,
        sep: str = ' of ',
        note: str = '',
        auxiliary: bool = False,
    ) -> tuple[int, int]:
        """Register an exact ordered ratio (e.g., `7 of 7` or `29/81`)."""
        num, den = int(numerator), int(denominator)
        tex = f'{format_tex_int(num)}{sep}{format_tex_int(den)}'
        self.emit(
            key,
            f'{num}/{den}',
            tex=tex,
            ratio=(num, den),
            ratio_sep=sep,
            note=note,
            auxiliary=auxiliary,
        )
        return (num, den)

    def emit_table(self, key: str, latex_rows: str) -> str:
        """Register generated LaTeX table body rows under `key`."""
        if not isinstance(key, str) or not _KEY_RE.match(key):
            raise ValueError(f'invalid emitter table key {key!r}')
        if key in self._tables:
            raise ValueError(f'duplicate emitter table key: {key!r}')
        self._tables[key] = latex_rows
        return latex_rows

    def check(self, name: str, condition: bool, detail: str = '') -> None:
        """Assert a computational invariant and record it in `numbers.json`."""
        ok = bool(condition)
        self._checks.append({'name': name, 'ok': ok, 'detail': detail})
        if not ok:
            raise AssertionError(f'compute check failed ({name}): {detail}')

    def save(self) -> Path:
        """Write deterministic canonical `numbers.json`."""
        payload = {
            'schema': 'paper-numbers-v1',
            'values': {k: self._values[k] for k in sorted(self._values)},
            'tables': {k: self._tables[k] for k in sorted(self._tables)},
            'checks': list(self._checks),
            'input_params': [
                {'key': k, 'raw': str(v.get('raw', '')),
                 'note': str(v.get('note') or '')}
                for k, v in sorted(self._values.items())
                if str(v.get('note') or '').startswith('input_param:')
            ],
        }
        serialized = json.dumps(payload, indent=2, sort_keys=True) + '\n'
        if _SAVE_CALLBACK is not None:
            return _SAVE_CALLBACK(serialized)
        assert self._out_path is not None
        self._out_path.parent.mkdir(parents=True, exist_ok=True)
        self._out_path.write_text(serialized, encoding='utf-8')
        return self._out_path
