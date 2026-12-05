# Hamilton's rule, general and narrow

This project proves that the regression form of Hamilton's rule is an identity for any finite population with real-valued genetic values and fitnesses, while selection favors a trait exactly when relatedness times benefit exceeds cost only for additive, frequency-independent payoffs, and that this narrow reading fails for an explicit synergistic payoff.

The Lean certificate checks the steps of those proofs; it does not check whether the definitions, premises, or data match real organisms, and whether any colony meets the additive assumptions is fieldwork.

Nowak, Tarnita, and Wilson, "The evolution of eusociality," *Nature* 466, 1057–1062 (2010), argued that Hamilton's rule holds only under restrictive conditions. Abbot et al., "Inclusive fitness theory and eusociality," *Nature* 471, E1–E4 (2011), replied in defense of inclusive-fitness theory. The regression form below is the Queller / Gardner reading of the rule: benefit and cost are partial regressions of fitness, and relatedness is a regression coefficient. No quotation from either paper is reproduced here.

## What the theorems say

Population quantities are functions `Fin n → ℝ`. Means and covariances use the census convention, dividing by `n`. `Cov(w, g)` is the quantity the Price equation identifies with mean fitness times the change in mean genetic value when transmission is unbiased. That identification is the reading of the covariance; the development does not derive a separate transmission model.

1. **`HamiltonRule.hamilton_regression_identity`**, and the same-sign form **`HamiltonRule.hamilton_regression_same_sign`**. Let `g` be own genetic value, `g'` partner genetic value, and `w` fitness. Let `b` and `c` be partial regression coefficients of fitness on `g'` and `g`: they solve the least-squares normal equations, and `c` is the negative of the coefficient on `g`. Let `r` be the regression of `g'` on `g`. If `Var(g) > 0`, then `Cov(w, g) = (r * b - c) * Var(g)`, so the two sides have the same sign. This is an identity, because it is the first normal equation rewritten. Linear independence of `g` and `g'` is not an extra hypothesis. When `g'` is an exact linear function of `g`, every solution gives the same `r * b - c` (`hamilton_index_unique`), and some solution still exists (`partial_regression_exists`). When the Gram determinant is nonzero, `regressionBenefit` and `regressionCost` are the coefficients given by Cramer's rule.

2. **`HamiltonRule.hamilton_additive_iff`**. If fitness is `baseline - c * g_i + b * g'_i` with those `b` and `c` fixed, and `Var(g) > 0`, then selection favors the trait if and only if `r * b > c`. "Favors" means `Cov(w, g) > 0`. The structural constants satisfy the normal equations (`additive_is_regression`), so this is the identity in (1) applied to an additive payoff.

3. **`HamiltonRule.Counterexample.narrow_form_fails_without_additivity`**. Four individuals have genetic values `(0, 0, 1, 1)`, partner values `(0, 1, 0, 1)`, and fitness `w = -g + g' + 4 * g * g'` (the four fitnesses are `0, 1, -1, 4`). The cost and benefit read off the linear terms are `c = 1` and `b = 1`. Relatedness is `0`, so `r * b - c < 0`, but `Cov(w, g) > 0`: those fixed constants get the direction of selection wrong. On the same numbers, the regression-defined `b` and `c` still satisfy the identity in (1). `cov_synergistic` is the general expansion: the additive Hamilton expression plus `synergy * Cov(g * g', g)`.

## Build

```sh
lake build
```

The toolchain file pins Lean 4.36.0, and `lakefile.toml` pins Mathlib `v4.36.0`. `AXIOMS.md` is the output of `lake env lean AxiomsPrint.lean` for the theorems above. `docs/index.html` restates this page.
