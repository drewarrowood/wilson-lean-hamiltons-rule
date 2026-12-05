/-
Copyright (c) 2026 Hamilton Rule Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hamilton Rule Project
-/
module

public import HamiltonRule.Regression

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The additive form of Hamilton's rule

If fitness is an affine function of own and partner genetic value, with constant cost and
benefit, those constants are partial regression coefficients. The general identity then says
that `Cov(w, g)` is positive exactly when `r * b > c`.
-/

@[expose] public section

noncomputable section

namespace HamiltonRule

variable {n : ℕ}

/-- Constant baseline, benefit, and cost in an additive payoff. -/
structure AdditivePayoff where
  baseline : ℝ
  benefit : ℝ
  cost : ℝ

/-- `w i = baseline - cost * g i + benefit * g' i`. -/
def additiveFitness (p : AdditivePayoff) (g g' : Fin n → ℝ) : Fin n → ℝ :=
  fun i => p.baseline - p.cost * g i + p.benefit * g' i

/-- Selection favors own genetic value when `Cov(w, g)` is positive.
With no transmission bias, the Price equation sets that covariance equal to
`mean fitness * Δ(mean g)`, so the sign agrees with the change in the mean whenever mean
fitness is positive. -/
def SelectionFavors (w g : Fin n → ℝ) : Prop :=
  0 < cov w g

lemma additiveFitness_decomp (p : AdditivePayoff) (g g' : Fin n → ℝ) :
    additiveFitness p g g' =
      (fun _ : Fin n => p.baseline) + ((-p.cost) • g) + (p.benefit • g') := by
  funext i
  simp only [additiveFitness, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma devProd_additive (p : AdditivePayoff) (g g' z : Fin n → ℝ) :
    devProd (additiveFitness p g g') z =
      (-p.cost) * devProd g z + p.benefit * devProd g' z := by
  rw [additiveFitness_decomp, devProd_add_left, devProd_add_left]
  rw [devProd_const_left, zero_add, devProd_smul_left, devProd_smul_left]

/-- For an additive payoff, the structural benefit and cost satisfy the normal equations. -/
theorem additive_is_regression (p : AdditivePayoff) (g g' : Fin n → ℝ) :
    IsRegressionCostBenefit (additiveFitness p g g') g g' p.benefit p.cost := by
  unfold IsRegressionCostBenefit IsPartialRegression
  constructor
  · exact (devProd_additive p g g' g).symm
  · exact (devProd_additive p g g' g').symm

/-- Additive Hamilton rule: selection favors the trait if and only if `r * b > c`. -/
theorem hamilton_additive_iff (p : AdditivePayoff) {g g' : Fin n → ℝ}
    (hv : 0 < variance g) :
    SelectionFavors (additiveFitness p g g') g ↔
      relatedness g g' * p.benefit > p.cost := by
  unfold SelectionFavors
  rw [hamilton_regression_identity (additive_is_regression p g g') hv]
  constructor
  · intro h
    have hsub : 0 < relatedness g g' * p.benefit - p.cost :=
      (mul_pos_iff_of_pos_right hv).1 h
    linarith
  · intro h
    have hsub : 0 < relatedness g g' * p.benefit - p.cost := by
      linarith
    exact mul_pos hsub hv

/-- A synergistic payoff adds `synergy * g i * g' i` to the additive payoff. -/
def synergisticFitness (baseline benefit cost synergy : ℝ) (g g' : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => baseline - cost * g i + benefit * g' i + synergy * (g i * g' i)

lemma synergisticFitness_decomp (baseline benefit cost synergy : ℝ) (g g' : Fin n → ℝ) :
    synergisticFitness baseline benefit cost synergy g g' =
      additiveFitness ⟨baseline, benefit, cost⟩ g g' +
        synergy • (fun i => g i * g' i) := by
  funext i
  simp only [synergisticFitness, additiveFitness, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- With synergy, `Cov(w, g)` is the additive Hamilton expression plus
`synergy * Cov(g * g', g)`. The extra term is what lets fixed `b` and `c` point the wrong way. -/
theorem cov_synergistic (baseline benefit cost synergy : ℝ) (g g' : Fin n → ℝ)
    (hv : 0 < variance g) :
    cov (synergisticFitness baseline benefit cost synergy g g') g =
      (relatedness g g' * benefit - cost) * variance g +
        synergy * cov (fun i => g i * g' i) g := by
  rw [synergisticFitness_decomp, cov_add_left, cov_smul_left]
  rw [hamilton_regression_identity
    (additive_is_regression ⟨baseline, benefit, cost⟩ g g') hv]

end HamiltonRule

end

end
