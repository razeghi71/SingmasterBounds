/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster

/-!
Prints the axioms on which the two main theorems depend. Run with

    lake env lean scripts/check_axioms.lean

The expected output is

    'Singmaster.mrstt' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Singmaster.N_le_sqrt_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/

#print axioms Singmaster.mrstt
#print axioms Singmaster.N_le_sqrt_log
