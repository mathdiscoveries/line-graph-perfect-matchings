/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LineGraphPerfectMatchings.Basic

/-!
# LineGraphPerfectMatchings Verification Entrypoint

Every main theorem exported by this library has its axiom footprint printed below and
restricted strictly to `{propext, Classical.choice, Quot.sound}` (`allow_native_decide: false`).
-/

#print axioms LineGraphPerfectMatchings.lem_p3
#print axioms LineGraphPerfectMatchings.lem_paths
#print axioms LineGraphPerfectMatchings.lem_run
#print axioms LineGraphPerfectMatchings.lem_middle
#print axioms LineGraphPerfectMatchings.thm_Fn
#print axioms LineGraphPerfectMatchings.lem_cut
#print axioms LineGraphPerfectMatchings.thm_ring
#print axioms LineGraphPerfectMatchings.cor_problems
#print axioms LineGraphPerfectMatchings.prop_f14count
