/-
Copyright (c) 2026 Hamilton Rule Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hamilton Rule Project
-/
module

public import HamiltonRule.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The regression form of Hamilton's rule

`b` and `c` are partial regression coefficients of fitness on partner genetic value and own
genetic value: they are defined by the least-squares normal equations. `r` is the simple
regression of partner genetic value on own genetic value. The identity
`Cov(w, g) = (r * b - c) * Var(g)` is then the first normal equation, rewritten.
-/

@[expose] public section

noncomputable section

namespace HamiltonRule

variable {n : ℕ}

/-- `betaG` and `betaGp` are population least-squares coefficients of `w` on `g` and `g'`,
with an intercept. The intercept is removed by centering, so the normal equations say that the
residual is orthogonal to both centered regressors. -/
def IsPartialRegression (w g g' : Fin n → ℝ) (betaG betaGp : ℝ) : Prop :=
  betaG * devProd g g + betaGp * devProd g' g = devProd w g ∧
    betaG * devProd g g' + betaGp * devProd g' g' = devProd w g'

/-- Queller–Gardner cost and benefit: `c = -β_{w g · g'}` and `b = β_{w g' · g}`. -/
def IsRegressionCostBenefit (w g g' : Fin n → ℝ) (b c : ℝ) : Prop :=
  IsPartialRegression w g g' (-c) b

/-- Gram determinant of the centered regressors `g` and `g'`. -/
def gramDet (g g' : Fin n → ℝ) : ℝ :=
  devProd g g * devProd g' g' - devProd g g' ^ 2

/-- Partial regression coefficient of `w` on `g`, controlling for `g'`. -/
def regressionBetaG (w g g' : Fin n → ℝ) : ℝ :=
  (devProd g' g' * devProd w g - devProd g g' * devProd w g') / gramDet g g'

/-- Partial regression coefficient of `w` on `g'`, controlling for `g`. -/
def regressionBetaGp (w g g' : Fin n → ℝ) : ℝ :=
  (devProd g g * devProd w g' - devProd g g' * devProd w g) / gramDet g g'

/-- Benefit read off as the partial regression on partner genetic value. -/
def regressionBenefit (w g g' : Fin n → ℝ) : ℝ :=
  regressionBetaGp w g g'

/-- Cost read off as the negative of the partial regression on own genetic value. -/
def regressionCost (w g g' : Fin n → ℝ) : ℝ :=
  -regressionBetaG w g g'

lemma sum_sq_affine (a b : Fin n → ℝ) (k : ℝ) :
    ∑ i, (a i - k * b i) ^ 2 =
      (∑ i, a i ^ 2) - 2 * k * (∑ i, a i * b i) + k ^ 2 * (∑ i, b i ^ 2) := by
  have hexpand : ∀ i, (a i - k * b i) ^ 2 =
      a i ^ 2 + -(2 * k * (a i * b i)) + k ^ 2 * (b i ^ 2) := by
    intro i
    ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hmid : ∑ i, (2 * k) * (a i * b i) = (2 * k) * ∑ i, a i * b i :=
    (Finset.mul_sum Finset.univ (fun i => a i * b i) (2 * k)).symm
  have hlast : ∑ i, (k ^ 2) * (b i ^ 2) = (k ^ 2) * ∑ i, b i ^ 2 :=
    (Finset.mul_sum Finset.univ (fun i => b i ^ 2) (k ^ 2)).symm
  rw [hmid, hlast]
  ring

lemma devProd_sq (x : Fin n → ℝ) :
    ∑ i, (x i - mean x) ^ 2 = devProd x x := by
  unfold devProd
  simp [sq]

lemma devProd_centered_mul (x y : Fin n → ℝ) :
    ∑ i, (x i - mean x) * (y i - mean y) = devProd x y := by
  rfl

/-- Sum of squared residuals of `g'` after its simple regression on `g`. -/
lemma residual_sum_sq {g g' : Fin n → ℝ} (hv : 0 < devProd g g) :
    ∑ i, (g' i - mean g' - (devProd g' g / devProd g g) * (g i - mean g)) ^ 2 =
      gramDet g g' / devProd g g := by
  rw [sum_sq_affine (fun i => g' i - mean g') (fun i => g i - mean g)
    (devProd g' g / devProd g g)]
  rw [devProd_sq g', devProd_sq g, devProd_centered_mul g' g]
  unfold gramDet
  rw [devProd_comm g g']
  field_simp [ne_of_gt hv]
  ring

lemma centered_proportional {g g' : Fin n → ℝ} (hv : 0 < devProd g g)
    (hdet : gramDet g g' = 0) (i : Fin n) :
    g' i - mean g' = (devProd g' g / devProd g g) * (g i - mean g) := by
  have hsum :
      ∑ j, (g' j - mean g' - (devProd g' g / devProd g g) * (g j - mean g)) ^ 2 = 0 := by
    rw [residual_sum_sq hv, hdet, zero_div]
  let residual : Fin n → ℝ := fun j =>
    g' j - mean g' - (devProd g' g / devProd g g) * (g j - mean g)
  have hi : residual i = 0 :=
    (Finset.sum_sq_eq_zero_iff (Finset.univ : Finset (Fin n)) residual).mp hsum i
      (Finset.mem_univ i)
  simpa [residual, sub_eq_zero] using hi

lemma devProd_of_centered_smul {x y g : Fin n → ℝ} {k : ℝ}
    (h : ∀ i, y i - mean y = k * (g i - mean g)) :
    devProd x y = k * devProd x g := by
  unfold devProd
  have hmul : ∀ i, (x i - mean x) * (y i - mean y) =
      k * ((x i - mean x) * (g i - mean g)) := by
    intro i
    rw [h i]
    ring
  simp_rw [hmul, ← Finset.mul_sum]

theorem regression_betas_normal (w g g' : Fin n → ℝ) (hdet : gramDet g g' ≠ 0) :
    IsPartialRegression w g g' (regressionBetaG w g g') (regressionBetaGp w g g') := by
  have hDne : devProd g g * devProd g' g' - devProd g g' ^ 2 ≠ 0 := by
    simpa [gramDet] using hdet
  unfold IsPartialRegression regressionBetaG regressionBetaGp gramDet
  set D := devProd g g * devProd g' g' - devProd g g' ^ 2
  set Ng := devProd g' g' * devProd w g - devProd g g' * devProd w g'
  set Np := devProd g g * devProd w g' - devProd g g' * devProd w g
  have hpoly1 : Ng * devProd g g + Np * devProd g g' = devProd w g * D := by
    unfold D Ng Np
    ring
  have hpoly2 : Ng * devProd g g' + Np * devProd g' g' = devProd w g' * D := by
    unfold D Ng Np
    ring
  have hcancel (a b : ℝ) : a / D * b * D = a * b := by
    field_simp [hDne]
  constructor
  · rw [devProd_comm g' g]
    apply mul_right_cancel₀ hDne
    calc
      (Ng / D * devProd g g + Np / D * devProd g g') * D =
          Ng / D * devProd g g * D + Np / D * devProd g g' * D := by ring
      _ = Ng * devProd g g + Np * devProd g g' := by rw [hcancel, hcancel]
      _ = devProd w g * D := hpoly1
  · apply mul_right_cancel₀ hDne
    calc
      (Ng / D * devProd g g' + Np / D * devProd g' g') * D =
          Ng / D * devProd g g' * D + Np / D * devProd g' g' * D := by ring
      _ = Ng * devProd g g' + Np * devProd g' g' := by rw [hcancel, hcancel]
      _ = devProd w g' * D := hpoly2

theorem regression_is_cost_benefit (w g g' : Fin n → ℝ) (hdet : gramDet g g' ≠ 0) :
    IsRegressionCostBenefit w g g'
      (regressionBenefit w g g') (regressionCost w g g') := by
  unfold IsRegressionCostBenefit regressionBenefit regressionCost
  simpa using regression_betas_normal w g g' hdet

/-- Partial regression coefficients exist whenever `Var(g) > 0`.
If `g'` is an exact linear function of `g`, the separate values of `b` and `c` are not unique;
the witness below sets the partner coefficient to `0` in that case. `hamilton_index_unique`
shows that every witness gives the same `r * b - c`. -/
theorem partial_regression_exists (w g g' : Fin n → ℝ) (hv : 0 < variance g) :
    ∃ b c, IsRegressionCostBenefit w g g' b c := by
  by_cases hdet : gramDet g g' = 0
  · refine ⟨0, -(devProd w g / devProd g g), ?_⟩
    have hvdev : 0 < devProd g g := devProd_self_pos hv
    unfold IsRegressionCostBenefit IsPartialRegression
    constructor
    · simp only [neg_neg, zero_mul, add_zero]
      field_simp [ne_of_gt hvdev]
    · simp only [neg_neg, zero_mul, add_zero]
      have hk : ∀ i, g' i - mean g' =
          (devProd g' g / devProd g g) * (g i - mean g) :=
        fun i => centered_proportional hvdev hdet i
      have hgg' : devProd g g' = (devProd g' g / devProd g g) * devProd g g :=
        devProd_of_centered_smul hk
      have hwg' : devProd w g' = (devProd g' g / devProd g g) * devProd w g :=
        devProd_of_centered_smul hk
      rw [hgg', hwg']
      field_simp [ne_of_gt hvdev]
  · exact ⟨regressionBenefit w g g', regressionCost w g g',
      regression_is_cost_benefit w g g' hdet⟩

/-- General Hamilton rule, as an equality.
`Cov(w, g)` is the Price-equation quantity `mean fitness * Δ(mean g)` when transmission is
unbiased. If `b` and `c` are partial regression coefficients and `r` regresses `g'` on `g`,
then this covariance equals `(r * b - c) * Var(g)`. -/
theorem hamilton_regression_identity {w g g' : Fin n → ℝ} {b c : ℝ}
    (h : IsRegressionCostBenefit w g g' b c) (hv : 0 < variance g) :
    cov w g = (relatedness g g' * b - c) * variance g := by
  rcases h with ⟨h1, _⟩
  have hV : devProd g g = variance g * (n : ℝ) := by
    simpa [variance] using devProd_eq_cov_mul g g
  have hC : devProd g' g = cov g' g * (n : ℝ) := devProd_eq_cov_mul g' g
  have hW : devProd w g = cov w g * (n : ℝ) := devProd_eq_cov_mul w g
  rw [hV, hC, hW] at h1
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n_ne_zero_of_variance_pos hv)
  have h1' : (-c) * variance g + b * cov g' g = cov w g := by
    apply mul_right_cancel₀ hn
    calc
      ((-c) * variance g + b * cov g' g) * (n : ℝ) =
          (-c) * (variance g * (n : ℝ)) + b * (cov g' g * (n : ℝ)) := by ring
      _ = cov w g * (n : ℝ) := h1
  have hcov : cov g' g = relatedness g g' * variance g :=
    (relatedness_mul_variance (ne_of_gt hv)).symm
  have hfin : cov w g = (-c) * variance g + b * (relatedness g g' * variance g) := by
    rw [← h1', hcov]
  rw [hfin]
  ring

/-- Every choice of partial regression coefficients yields the same `r * b - c`. -/
theorem hamilton_index_unique {w g g' : Fin n → ℝ} {b1 c1 b2 c2 : ℝ}
    (h1 : IsRegressionCostBenefit w g g' b1 c1)
    (h2 : IsRegressionCostBenefit w g g' b2 c2) (hv : 0 < variance g) :
    relatedness g g' * b1 - c1 = relatedness g g' * b2 - c2 := by
  have e1 := hamilton_regression_identity h1 hv
  have e2 := hamilton_regression_identity h2 hv
  apply mul_right_cancel₀ (ne_of_gt hv)
  calc
    (relatedness g g' * b1 - c1) * variance g = cov w g := e1.symm
    _ = (relatedness g g' * b2 - c2) * variance g := e2

/-- The Price-equation form: `Cov(w, g)` and `(r * b - c) * Var(g)` have the same sign. -/
theorem hamilton_regression_same_sign {w g g' : Fin n → ℝ} {b c : ℝ}
    (h : IsRegressionCostBenefit w g g' b c) (hv : 0 < variance g) :
    SameSign (cov w g) ((relatedness g g' * b - c) * variance g) :=
  sameSign_of_eq (hamilton_regression_identity h hv)

/-- Because `Var(g) > 0`, `Cov(w, g)` and the index `r * b - c` themselves have the same sign. -/
theorem hamilton_regression_index_same_sign {w g g' : Fin n → ℝ} {b c : ℝ}
    (h : IsRegressionCostBenefit w g g' b c) (hv : 0 < variance g) :
    SameSign (cov w g) (relatedness g g' * b - c) := by
  have heq := hamilton_regression_identity h hv
  rcases lt_trichotomy (relatedness g g' * b - c) 0 with hlt | heq0 | hgt
  · refine Or.inr (Or.inr ⟨?_, hlt⟩)
    rw [heq]
    exact mul_neg_of_neg_of_pos hlt hv
  · refine Or.inr (Or.inl ⟨?_, heq0⟩)
    rw [heq, heq0, zero_mul]
  · refine Or.inl ⟨?_, hgt⟩
    rw [heq]
    exact mul_pos hgt hv

end HamiltonRule

end

end
