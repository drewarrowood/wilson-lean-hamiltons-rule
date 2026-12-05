/-
Copyright (c) 2026 Hamilton Rule Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hamilton Rule Project
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Census means and covariances

Finite populations are functions `Fin n → ℝ`. Means, covariances, and variances use the census
convention: divide by the population size `n`.
-/

@[expose] public section

namespace HamiltonRule

variable {n : ℕ}

/-- Population mean. For the empty population Lean's field convention gives `0`. -/
noncomputable def mean (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i) / (n : ℝ)

/-- Sum of products of deviations from the population mean. -/
noncomputable def devProd (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (x i - mean x) * (y i - mean y)

/-- Census covariance, `devProd x y / n`. -/
noncomputable def cov (x y : Fin n → ℝ) : ℝ :=
  devProd x y / (n : ℝ)

/-- Census variance. -/
noncomputable def variance (x : Fin n → ℝ) : ℝ :=
  cov x x

/-- Relatedness: the simple regression coefficient of partner genetic value `g'` on `g`. -/
noncomputable def relatedness (g g' : Fin n → ℝ) : ℝ :=
  cov g' g / variance g

lemma mean_const (hn : n ≠ 0) (a : ℝ) : mean (fun _ : Fin n => a) = a := by
  unfold mean
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]

lemma mean_add (x y : Fin n → ℝ) : mean (x + y) = mean x + mean y := by
  unfold mean
  simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]

lemma mean_smul (c : ℝ) (x : Fin n → ℝ) : mean (c • x) = c * mean x := by
  unfold mean
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, mul_div_assoc]

lemma devProd_comm (x y : Fin n → ℝ) : devProd x y = devProd y x := by
  unfold devProd
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

lemma devProd_eq_cov_mul (x y : Fin n → ℝ) : devProd x y = cov x y * (n : ℝ) := by
  unfold cov
  by_cases hn : n = 0
  · subst hn
    simp [devProd]
  · exact (div_mul_cancel₀ (devProd x y) (Nat.cast_ne_zero.mpr hn)).symm

lemma devProd_const_left (a : ℝ) (y : Fin n → ℝ) : devProd (fun _ : Fin n => a) y = 0 := by
  unfold devProd
  by_cases hn : n = 0
  · subst hn
    simp
  · simp [mean_const hn]

lemma devProd_add_left (x y z : Fin n → ℝ) : devProd (x + y) z = devProd x z + devProd y z := by
  unfold devProd
  simp only [Pi.add_apply, mean_add]
  have h : ∀ i, x i + y i - (mean x + mean y) = (x i - mean x) + (y i - mean y) := by
    intro i
    ring
  simp_rw [h, add_mul, Finset.sum_add_distrib]

lemma devProd_smul_left (c : ℝ) (x y : Fin n → ℝ) :
    devProd (c • x) y = c * devProd x y := by
  unfold devProd
  simp only [Pi.smul_apply, smul_eq_mul, mean_smul]
  have h : ∀ i, c * x i - c * mean x = c * (x i - mean x) := by
    intro i
    ring
  simp_rw [h, mul_assoc, Finset.mul_sum]

lemma cov_add_left (x y z : Fin n → ℝ) : cov (x + y) z = cov x z + cov y z := by
  unfold cov
  rw [devProd_add_left, add_div]

lemma cov_smul_left (c : ℝ) (x y : Fin n → ℝ) : cov (c • x) y = c * cov x y := by
  unfold cov
  rw [devProd_smul_left, mul_div_assoc]

lemma cov_const_left (a : ℝ) (y : Fin n → ℝ) : cov (fun _ : Fin n => a) y = 0 := by
  unfold cov
  rw [devProd_const_left, zero_div]

lemma cov_comm (x y : Fin n → ℝ) : cov x y = cov y x := by
  unfold cov
  rw [devProd_comm]

lemma variance_eq_cov (x : Fin n → ℝ) : variance x = cov x x := rfl

lemma n_pos_of_variance_pos {g : Fin n → ℝ} (hv : 0 < variance g) : 0 < n := by
  by_contra h
  have hn : n = 0 := Nat.eq_zero_of_not_pos h
  subst hn
  unfold variance cov devProd mean at hv
  simp at hv

lemma n_ne_zero_of_variance_pos {g : Fin n → ℝ} (hv : 0 < variance g) : n ≠ 0 :=
  Nat.ne_of_gt (n_pos_of_variance_pos hv)

lemma devProd_self_pos {g : Fin n → ℝ} (hv : 0 < variance g) : 0 < devProd g g := by
  have hmul : devProd g g = variance g * (n : ℝ) := by
    simpa [variance] using devProd_eq_cov_mul g g
  rw [hmul]
  exact mul_pos hv (Nat.cast_pos.mpr (n_pos_of_variance_pos hv))

lemma relatedness_mul_variance {g g' : Fin n → ℝ} (hv : variance g ≠ 0) :
    relatedness g g' * variance g = cov g' g := by
  unfold relatedness
  exact div_mul_cancel₀ _ hv

/-- Two real numbers have the same sign, taking zero as its own sign. -/
def SameSign (x y : ℝ) : Prop :=
  (0 < x ∧ 0 < y) ∨ (x = 0 ∧ y = 0) ∨ (x < 0 ∧ y < 0)

theorem sameSign_of_eq {x y : ℝ} (h : x = y) : SameSign x y := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact Or.inr (Or.inr ⟨hx, h ▸ hx⟩)
  · exact Or.inr (Or.inl ⟨hx, h ▸ hx⟩)
  · exact Or.inl ⟨hx, h ▸ hx⟩

end HamiltonRule

end
