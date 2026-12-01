/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Diagonalization of circulant matrices by the discrete Fourier transform

For `N : ℕ` with `NeZero N`, the discrete Fourier matrix `dftMatrix N` has rows and columns
indexed by `ZMod N`, and its `(k, j)` entry is the negative standard additive character
`e(-jk/N)`. It is the matrix of Mathlib's discrete Fourier transform `ZMod.dft`: its product
with a vector is the transform of that vector.

The Fourier matrix diagonalizes every circulant matrix: if `circulant v` is the matrix with
`(i, j)` entry `v (i - j)`, then
`dftMatrix N * circulant v = diagonal (dft v) * dftMatrix N`.

## Main definitions

* `TauCeti.dftMatrix`: the discrete Fourier matrix on `ZMod N`.

## Main results

* `TauCeti.dftMatrix_mul_circulant`: the Fourier matrix diagonalizes a circulant matrix, with
  the Fourier transform of the circulant vector on the diagonal.
-/

open Matrix

public section

namespace TauCeti

/-- The discrete Fourier matrix on `ZMod N`: its `(k, j)` entry is the standard additive
character at `-(j * k)`, that is, `e(-jk/N)`. The `k`-th row is the conjugate of the `k`-th
Fourier character. -/
noncomputable def dftMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  fun k j => (ZMod.stdAddChar (-(j * k)) : ℂ)

/-- **The Fourier matrix diagonalizes a circulant matrix.** For every `v : ZMod N → ℂ`,
`dftMatrix N * circulant v = diagonal (dft v) * dftMatrix N`. Thus the columns of the inverse
Fourier matrix, the characters `j ↦ e(jk/N)`, are eigenvectors of `circulant v` with eigenvalues
the Fourier coefficients of `v`. -/
theorem dftMatrix_mul_circulant {N : ℕ} [NeZero N] (v : ZMod N → ℂ) :
    dftMatrix N * circulant v = diagonal (ZMod.dft v) * dftMatrix N := by
  ext k j
  rw [Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, dftMatrix, Matrix.circulant_apply, ZMod.dft_apply, smul_eq_mul]
  have hsum :
      (∑ x : ZMod N, (ZMod.stdAddChar (-(x * k)) : ℂ) * v x) *
          (ZMod.stdAddChar (-(j * k)) : ℂ) =
        ∑ x : ZMod N, ((ZMod.stdAddChar (-(x * k)) : ℂ) * v x) *
          (ZMod.stdAddChar (-(j * k)) : ℂ) := by
    simpa using Finset.sum_mul (s := Finset.univ)
      (fun x : ZMod N => (ZMod.stdAddChar (-(x * k)) : ℂ) * v x)
      ((ZMod.stdAddChar (-(j * k)) : ℂ))
  rw [hsum]
  refine Fintype.sum_equiv (Equiv.subRight j)
    (fun i : ZMod N => (ZMod.stdAddChar (-(i * k)) : ℂ) * v (i - j))
    (fun x : ZMod N => ((ZMod.stdAddChar (-(x * k)) : ℂ) * v x) *
      (ZMod.stdAddChar (-(j * k)) : ℂ)) ?_
  intro i
  simp only [Equiv.subRight_apply]
  have h : (-(i * k) : ZMod N) = -((i - j) * k) + -(j * k) := by ring
  rw [h, AddChar.map_add_eq_mul]
  ring

end TauCeti
