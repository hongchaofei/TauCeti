/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Finite subcovers by bounded open intervals with a cost bound

For a compact set `K ⊆ ℝ` covered by the bounded open intervals `Set.Ioo (a n) (b n)`, there is a
finite subcover indexed by a `Finset` of the original indices `ℕ`, and the total
`ENNReal.ofReal (b n - a n)` cost of that finite subcover is at most the full nonnegative sum
over all `n`.

This specializes Mathlib's finite-subcover extraction for compact sets
(`IsCompact.elim_finite_subcover`) to real intervals, and compares the finite cost with the
infinite one using the unconditional nonnegativity of `ENNReal` sums (`sum_le_tsum`).
-/

public section

namespace TauCeti

/-- **Finite subcover of a compact set by bounded open intervals, without increasing the cost.**

If a compact set `K ⊆ ℝ` is contained in the union of the bounded open intervals
`Set.Ioo (a n) (b n)`, then `K` is contained in the union of the intervals indexed by some
`Finset s : Finset ℕ`, and the sum over `s` of the interval lengths
`ENNReal.ofReal (b n - a n)` is at most the sum over all `n`. -/
theorem exists_finset_Ioo_cover_sum_le_tsum {K : Set ℝ} (hK : IsCompact K) {a b : ℕ → ℝ}
    (hcover : K ⊆ ⋃ n, Set.Ioo (a n) (b n)) :
    ∃ s : Finset ℕ, K ⊆ ⋃ n ∈ s, Set.Ioo (a n) (b n) ∧
      ∑ n ∈ s, ENNReal.ofReal (b n - a n) ≤ ∑' n, ENNReal.ofReal (b n - a n) := by
  obtain ⟨s, hs⟩ :=
    hK.elim_finite_subcover (fun n => Set.Ioo (a n) (b n)) (fun _ => isOpen_Ioo) hcover
  exact ⟨s, hs, sum_le_tsum s⟩

end TauCeti
