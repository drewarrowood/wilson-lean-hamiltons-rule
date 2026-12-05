/-
Copyright (c) 2026 Hamilton Rule Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hamilton Rule Project
-/
module

public import HamiltonRule.Additive
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.NormNum

/-!
# A synergistic payoff where fixed cost and benefit get the sign wrong

Four individuals, with genetic values `(0, 0, 1, 1)` and partner values `(0, 1, 0, 1)`.
Fitness is `w = -g + g' + 4 * g * g'`. The coefficients `b = 1` and `c = 1` of the linear
terms give `r * b - c < 0`, but `Cov(w, g) > 0`. The regression coefficients of theorem
`hamilton_regression_identity` still satisfy that identity on the same population.
-/

@[expose] public section

noncomputable section

namespace HamiltonRule
namespace Counterexample

/-- Own genetic values of the four individuals. -/
def g : Fin 4 → ℝ := ![0, 0, 1, 1]

/-- Partner genetic values. This design is orthogonal to `g`. -/
def g' : Fin 4 → ℝ := ![0, 1, 0, 1]

/-- Benefit read off the linear term of the synergistic payoff. -/
def naiveBenefit : ℝ := 1

/-- Cost read off the linear term of the synergistic payoff. -/
def naiveCost : ℝ := 1

/-- Coefficient of the non-additive term `g * g'`. -/
def synergy : ℝ := 4

/-- Baseline fitness. -/
def baseline : ℝ := 0

/-- `w = baseline - naiveCost * g + naiveBenefit * g' + synergy * g * g'`. -/
def w : Fin 4 → ℝ :=
  synergisticFitness baseline naiveBenefit naiveCost synergy g g'

lemma sum_g : ∑ i, g i = 2 := by
  simp [g, Fin.sum_univ_four]
  norm_num

lemma sum_g' : ∑ i, g' i = 2 := by
  simp [g', Fin.sum_univ_four]
  norm_num

lemma mean_g : mean g = 1 / 2 := by
  unfold mean
  rw [sum_g]
  norm_num

lemma mean_g' : mean g' = 1 / 2 := by
  unfold mean
  rw [sum_g']
  norm_num

lemma devProd_g_g : devProd g g = 1 := by
  unfold devProd
  rw [mean_g]
  simp [g, Fin.sum_univ_four]
  norm_num

lemma devProd_g'_g' : devProd g' g' = 1 := by
  unfold devProd
  rw [mean_g']
  simp [g', Fin.sum_univ_four]
  norm_num

lemma devProd_g_g' : devProd g g' = 0 := by
  unfold devProd
  rw [mean_g, mean_g']
  simp [g, g', Fin.sum_univ_four]
  norm_num

lemma sum_product : ∑ i, g i * g' i = 1 := by
  simp [g, g', Fin.sum_univ_four]

lemma mean_product : mean (fun i => g i * g' i) = 1 / 4 := by
  unfold mean
  rw [sum_product]
  norm_num

lemma devProd_product_g : devProd (fun i => g i * g' i) g = 1 / 2 := by
  unfold devProd
  rw [mean_g, mean_product]
  simp [g, g', Fin.sum_univ_four]
  norm_num

lemma variance_g : variance g = 1 / 4 := by
  unfold variance cov
  rw [devProd_g_g]
  norm_num

lemma variance_g_pos : 0 < variance g := by
  rw [variance_g]
  norm_num

lemma cov_g'_g : cov g' g = 0 := by
  unfold cov
  rw [devProd_comm, devProd_g_g']
  norm_num

lemma relatedness_zero : relatedness g g' = 0 := by
  unfold relatedness
  rw [cov_g'_g, variance_g]
  norm_num

lemma cov_product_g : cov (fun i => g i * g' i) g = 1 / 8 := by
  unfold cov
  rw [devProd_product_g]
  norm_num

lemma gramDet_pos : gramDet g g' = 1 := by
  unfold gramDet
  rw [devProd_g_g, devProd_g'_g', devProd_g_g']
  norm_num

lemma cov_w : cov w g = 1 / 4 := by
  have hv : 0 < variance g := variance_g_pos
  rw [w, cov_synergistic baseline naiveBenefit naiveCost synergy g g' hv]
  rw [relatedness_zero, variance_g, cov_product_g]
  simp [naiveBenefit, naiveCost, synergy]
  norm_num

lemma w_values : w 0 = 0 ∧ w 1 = 1 ∧ w 2 = -1 ∧ w 3 = 4 := by
  simp [w, synergisticFitness, baseline, naiveBenefit, naiveCost, synergy, g, g']

/-- Fixed cost and benefit taken from the linear terms of `w = -g + g' + 4 g g'`
do not predict the direction of selection: `r * b - c < 0`, but `Cov(w, g) > 0`.
The regression-defined `b` and `c` still obey `hamilton_regression_identity`. -/
theorem narrow_form_fails_without_additivity :
    relatedness g g' * naiveBenefit - naiveCost < 0 ∧
      SelectionFavors w g ∧
      cov w g =
        (relatedness g g' * regressionBenefit w g g' -
            regressionCost w g g') * variance g := by
  refine ⟨?_, ?_, ?_⟩
  · rw [relatedness_zero]
    simp [naiveBenefit, naiveCost]
  · unfold SelectionFavors
    rw [cov_w]
    norm_num
  · exact hamilton_regression_identity
      (regression_is_cost_benefit w g g' (by simp [gramDet_pos])) variance_g_pos

end Counterexample
end HamiltonRule

end

end
