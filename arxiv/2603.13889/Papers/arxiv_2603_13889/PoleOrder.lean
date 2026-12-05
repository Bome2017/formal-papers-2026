module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kaczorowski, Alberto Perelli, "A note
   on the invariants of the $L$-functions", arXiv:2603.13889v1, https://arxiv.org/abs/2603.13889v1,
   DOI: https://doi.org/10.7169/facm/240908-15-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13889.Stability

/-!
# Reduction to Reduced Gamma Factors and Pole-Order Multiplicity

Provides two key ingredients for transforming functional-equation-equivalent admissible Gamma
factors into one another via multiplication and factorial moves:

1. **Well-definedness on `RatFunc ℂ` and reduction to $0 \le \mathrm{Re}(\mu_j) < 1$**: proves
   that $H^*(n; R\gamma)$ depends only on `(rg.toRatFunc, rg.gamma)` (invariant under cancelling
   common linear factors), and shows that any admissible `GammaFactor` $g$ can be transformed by
   repeated expanding factorial steps (`FactExpandStep`) into a reduced admissible `GammaFactor`
   (`GammaFactor.IsReduced`) with positive real leading coefficient $\kappa > 0$ while maintaining
   `(rg'.gamma.eval s)⁻¹ = polyFactor rg' s * (g.eval s)⁻¹` identically on $\mathbb{C}$ (and
   taking zero steps when $g$ is already reduced).
2. **Exact zero multiplicity of $(g(s))^{-1}$**: for every admissible `GammaFactor` $g$ and every
   $z \in \mathbb{C}$, the order of vanishing of the entire function $s \mapsto (g(s))^{-1}$ at $z$
   equals `poleCount g z`, the number of factors $(\lambda, \mu) \in g.\mathrm{factors}$ (counted
   with multiplicity) for which $\lambda z + \mu \in -\mathbb{N}$.

## Main declarations

- `hStarInvariant_eq_of_toRatFunc_eq`, `basicInvariants_eq_of_toRatFunc_eq`: invariance of
  $H^*(n; R\gamma)$ and `basicInvariants` under common-factor cancellation in `RatFunc ℂ`.
- `polyFactor`, `eval_numPoly`: polynomial prefactor $\kappa \prod_{\alpha \in \mathrm{zeros}}
  (s - \alpha)$ and its agreement with `Polynomial.eval s rg.numPoly`.
- `inv_gamma_eval_of_multStep`: reciprocal transformation
  `(rg'.gamma.eval s)⁻¹ = multFormulaConst m mu * (rg.gamma.eval s)⁻¹` along `MultStep`.
- `exists_reduced_of_gammaFactor`: transforms any admissible `GammaFactor` into a reduced
  admissible `GammaFactor` via `FactExpandStep` moves with positive real leading coefficient.
- `poleCount`, `exists_tendsto_inv_eval_div_pow_ne_zero`,
  `poleCount_eq_of_eventually_ratio_ne_zero`: exact pole-order multiplicity and invariance under
  nonzero continuous multipliers.

## Source correspondence

- `note-invar.tex` (`arXiv:2603.13889v1`):
  - Section 2: `hStarInvariant_eq_of_toRatFunc_eq`.
  - Section 1 & Section 3 (reduction to $0 \le \mathrm{Re}(\mu_j) < 1$ and pole-order matching of
    reduced Gamma factors, citing Kaczorowski–Perelli 2000): `exists_reduced_of_gammaFactor`,
    `poleCount`, `poleCount_eq_of_eventually_ratio_ne_zero`.

## Formalization Notes

None.
-/

public section

open Complex Filter Polynomial Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2603_13889

open SelbergClass

/-! ### 1. Well-Definedness on `RatFunc ℂ`, Polynomial Prefactors, and Reduction -/

/-- Reflexivity of `FormulaReachable`. -/
theorem FormulaReachable.refl (rg : RationalGammaFactor) : FormulaReachable rg rg :=
  (formulaReachable_def rg rg).mpr Relation.ReflTransGen.refl

/-- Prepend a single `FormulaStep` to a `FormulaReachable` chain. -/
theorem FormulaStep.head_formulaReachable {a b c : RationalGammaFactor}
    (hab : FormulaStep a b) (hbc : FormulaReachable b c) : FormulaReachable a c :=
  (formulaReachable_def a c).mpr
    (Relation.ReflTransGen.head hab ((formulaReachable_def b c).mp hbc))

/-- Append a single `FormulaStep` to a `FormulaReachable` chain. -/
theorem FormulaReachable.tail_step {a b c : RationalGammaFactor}
    (hab : FormulaReachable a b) (hbc : FormulaStep b c) : FormulaReachable a c :=
  (formulaReachable_def a c).mpr
    (Relation.ReflTransGen.tail ((formulaReachable_def a b).mp hab) hbc)

/-- $H^*(n; R\gamma)$ depends only on the rational function `rg.toRatFunc : RatFunc ℂ` and the
underlying `GammaFactor` `rg.gamma` (cancelling common linear factors $(s - \alpha)/(s - \alpha)$
leaves $H^*$ unchanged). -/
theorem hStarInvariant_eq_of_toRatFunc_eq {rg₁ rg₂ : RationalGammaFactor}
    (h₁ : rg₁.leadCoeff ≠ 0) (h₂ : rg₂.leadCoeff ≠ 0)
    (hrat : rg₁.toRatFunc = rg₂.toRatFunc) (hgam : rg₁.gamma = rg₂.gamma) (n : ℕ) :
    rg₁.hStarInvariant n = rg₂.hStarInvariant n := by
  have hnum₁ : rg₁.numPoly ≠ 0 := fun h0 ↦
    h₁ (by simpa using congrArg Polynomial.leadingCoeff h0)
  have hnum₂ : rg₂.numPoly ≠ 0 := fun h0 ↦
    h₂ (by simpa using congrArg Polynomial.leadingCoeff h0)
  have hden₁ : rg₁.denomPoly ≠ 0 := rg₁.monic_denomPoly.ne_zero
  have hden₂ : rg₂.denomPoly ≠ 0 := rg₂.monic_denomPoly.ne_zero
  have hinj := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  have hden₁_rf : algebraMap ℂ[X] (RatFunc ℂ) rg₁.denomPoly ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hden₁
  have hden₂_rf : algebraMap ℂ[X] (RatFunc ℂ) rg₂.denomPoly ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hden₂
  rw [RationalGammaFactor.toRatFunc_def, RationalGammaFactor.toRatFunc_def,
    div_eq_div_iff hden₁_rf hden₂_rf, ← map_mul, ← map_mul] at hrat
  have hpoly := hinj hrat
  have hroots := congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_mul (mul_ne_zero hnum₁ hden₂),
    Polynomial.roots_mul (mul_ne_zero hnum₂ hden₁),
    RationalGammaFactor.roots_numPoly h₁, RationalGammaFactor.roots_denomPoly,
    RationalGammaFactor.roots_numPoly h₂, RationalGammaFactor.roots_denomPoly] at hroots
  cases n with
  | zero =>
    rw [RationalGammaFactor.hStarInvariant_zero, RationalGammaFactor.hStarInvariant_zero, hgam]
  | succ k =>
    have hsum := congrArg (fun M : Multiset ℂ ↦ (M.map fun z : ℂ ↦ z ^ k).sum) hroots
    simp only [Multiset.map_add, Multiset.sum_add] at hsum
    have hdiff :
        (rg₁.poles.map fun β : ℂ ↦ β ^ k).sum - (rg₁.zeros.map fun α : ℂ ↦ α ^ k).sum =
          (rg₂.poles.map fun β : ℂ ↦ β ^ k).sum - (rg₂.zeros.map fun α : ℂ ↦ α ^ k).sum := by
      linear_combination -hsum
    rw [RationalGammaFactor.hStarInvariant_succ, RationalGammaFactor.hStarInvariant_succ,
      hgam, hdiff]

/-- `RationalGammaFactor.basicInvariants` depends only on `rg.toRatFunc` and `rg.gamma`. -/
theorem basicInvariants_eq_of_toRatFunc_eq {rg₁ rg₂ : RationalGammaFactor}
    (h₁ : rg₁.leadCoeff ≠ 0) (h₂ : rg₂.leadCoeff ≠ 0)
    (hrat : rg₁.toRatFunc = rg₂.toRatFunc) (hgam : rg₁.gamma = rg₂.gamma) :
    rg₁.basicInvariants = rg₂.basicInvariants := by
  ext n
  · simp [hgam]
  · simp [hgam]
  · simpa using hStarInvariant_eq_of_toRatFunc_eq h₁ h₂ hrat hgam n

/-- The polynomial prefactor $\kappa \prod_{\alpha \in \mathrm{zeros}} (s - \alpha)$ of a
pole-free rational-extended Gamma factor. -/
noncomputable def polyFactor (rg : RationalGammaFactor) (s : ℂ) : ℂ :=
  rg.leadCoeff * (rg.zeros.map fun α ↦ s - α).prod

theorem polyFactor_def (rg : RationalGammaFactor) (s : ℂ) :
    polyFactor rg s = rg.leadCoeff * (rg.zeros.map fun α ↦ s - α).prod := by rfl

@[simp, grind =]
theorem polyFactor_ofGammaFactor (g : GammaFactor) (s : ℂ) :
    polyFactor (RationalGammaFactor.ofGammaFactor g) s = 1 := by
  simp [polyFactor_def]

/-- Polynomial evaluation of `rg.numPoly` at $s \in \mathbb{C}$ equals `polyFactor rg s`. -/
theorem eval_numPoly (rg : RationalGammaFactor) (s : ℂ) :
    Polynomial.eval s rg.numPoly = polyFactor rg s := by
  rw [RationalGammaFactor.numPoly_def, polyFactor_def, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_multiset_prod]
  congr 1
  rw [Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ ?_)
  simp

/-- Nonvanishing of `polyFactor rg z` whenever `rg.leadCoeff ≠ 0` and $z \notin \mathrm{zeros}$. -/
theorem polyFactor_ne_zero {rg : RationalGammaFactor} (hlead : rg.leadCoeff ≠ 0) {z : ℂ}
    (hz : z ∉ rg.zeros) : polyFactor rg z ≠ 0 := by
  rw [polyFactor_def]
  refine mul_ne_zero hlead fun h0 ↦ ?_
  rw [Multiset.prod_eq_zero_iff] at h0
  obtain ⟨α, hα, hsub⟩ := Multiset.mem_map.mp h0
  exact hz (sub_eq_zero.mp hsub ▸ hα)

/-- Continuity of `polyFactor rg`. -/
theorem continuous_polyFactor (rg : RationalGammaFactor) : Continuous (polyFactor rg) := by
  rw [show polyFactor rg = fun s ↦ Polynomial.eval s rg.numPoly from
    funext fun s ↦ (eval_numPoly rg s).symm]
  exact rg.numPoly.continuous

/-- Identity `(Complex.Gamma w)⁻¹ = w * (Complex.Gamma (w + 1))⁻¹` valid for all $w \in \mathbb{C}$,
including $w = 0$. -/
theorem inv_Gamma_eq_mul_inv_Gamma_add_one (w : ℂ) :
    (Complex.Gamma w)⁻¹ = w * (Complex.Gamma (w + 1))⁻¹ := by
  by_cases hw : w = 0
  · subst hw; simp [Complex.Gamma_zero]
  · rw [Complex.Gamma_add_one w hw, mul_inv, mul_inv_cancel_left₀ hw]

/-- Step preservation of `(rg.gamma.eval s)⁻¹ = polyFactor rg s * (g₀.eval s)⁻¹` along
`FactExpandStep`. -/
theorem inv_eval_of_factExpandStep {rg rg' : RationalGammaFactor}
    (h : FactExpandStep rg rg') (g₀ : GammaFactor)
    (hinv : ∀ z : ℂ, (rg.gamma.eval z)⁻¹ = polyFactor rg z * (g₀.eval z)⁻¹) (s : ℂ) :
    (rg'.gamma.eval s)⁻¹ = polyFactor rg' s * (g₀.eval s)⁻¹ := by
  rw [factExpandStep_def] at h
  obtain ⟨lam, mu, M, hlam, _, hf, hlead, hz, _, _, hQ, hf'⟩ := h
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  set L : ℂ := (lam : ℂ) * (s - (1 - mu) / (lam : ℂ))
  have hpf : polyFactor rg' s = L * polyFactor rg s := by
    rw [polyFactor_def, polyFactor_def, hlead, hz, Multiset.map_cons, Multiset.prod_cons]
    dsimp [L]
    ring
  have hgam : (rg'.gamma.eval s)⁻¹ = L * (rg.gamma.eval s)⁻¹ := by
    rw [GammaFactor.inv_eval_eq_prod, GammaFactor.inv_eval_eq_prod, hQ, hf, hf']
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hg1 :
        (Complex.Gamma ((lam : ℂ) * s + (mu - 1)))⁻¹ =
          L * (Complex.Gamma ((lam : ℂ) * s + mu))⁻¹ := by
      have harg : (lam : ℂ) * s + mu = ((lam : ℂ) * s + (mu - 1)) + 1 := by ring
      have hlin : L = (lam : ℂ) * s + (mu - 1) := by
        dsimp [L]
        field_simp [hlam_ne]
        ring
      rw [harg, inv_Gamma_eq_mul_inv_Gamma_add_one ((lam : ℂ) * s + (mu - 1)), ← hlin]
    rw [hg1]
    ring
  calc (rg'.gamma.eval s)⁻¹ = L * (rg.gamma.eval s)⁻¹ := hgam
    _ = L * (polyFactor rg s * (g₀.eval s)⁻¹) := by rw [hinv s]
    _ = (L * polyFactor rg s) * (g₀.eval s)⁻¹ := by ring
    _ = polyFactor rg' s * (g₀.eval s)⁻¹ := by rw [hpf]

/-- Entire-reciprocal transformation along `MultStep`: since `MultStep` leaves $R(s)$ unchanged,
`(rg'.gamma.eval s)⁻¹ = multFormulaConst m mu * (rg.gamma.eval s)⁻¹` identically on $\mathbb{C}$. -/
theorem inv_gamma_eval_of_multStep {rg rg' : RationalGammaFactor} (hadm : rg.IsAdmissible)
    (h : MultStep rg rg') :
    ∃ M : ℂ, M ≠ 0 ∧
      (∀ s : ℂ, (rg'.gamma.eval s)⁻¹ = M * (rg.gamma.eval s)⁻¹) ∧
      rg'.gamma.omega = rg.gamma.omega * starRingEnd ℂ M / M := by
  rw [multStep_def] at h
  obtain ⟨lam, mu, rest, m, _, _, hm, hf, _, _, _, hω, hQ, hf'⟩ := h
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hc_ne : multFormulaConst m mu ≠ 0 := multFormulaConst_ne_zero hm mu
  refine ⟨multFormulaConst m mu, hc_ne, fun s ↦ ?_, hω⟩
  have hmult := inv_gamma_eq_inv_multFormulaConst_mul_prod hm ((lam : ℂ) * s + mu)
  have hcz_ne : multFormulaConst m ((lam : ℂ) * s + mu) ≠ 0 :=
    multFormulaConst_ne_zero hm ((lam : ℂ) * s + mu)
  have hprod_eq :
      (∏ k ∈ Finset.range m, (Complex.Gamma (((lam : ℂ) * s + mu + k) / m))⁻¹) =
        multFormulaConst m ((lam : ℂ) * s + mu) * (Complex.Gamma ((lam : ℂ) * s + mu))⁻¹ := by
    rw [hmult, mul_inv_cancel_left₀ hcz_ne]
  rw [GammaFactor.inv_eval_eq_prod, GammaFactor.inv_eval_eq_prod, hQ, hf, hf']
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_add, Multiset.prod_add,
    Multiset.map_map, Function.comp_apply]
  have hprod_fin :
      ((Finset.range m).val.map fun k : ℕ ↦
          (Complex.Gamma (((lam / (m : ℝ) : ℝ) : ℂ) * s + (mu + (k : ℂ)) / (m : ℂ)))⁻¹).prod =
        ∏ k ∈ Finset.range m,
          (Complex.Gamma (((lam : ℂ) * s + mu + (k : ℂ)) / (m : ℂ)))⁻¹ := by
    change (∏ k ∈ Finset.range m,
        (Complex.Gamma (((lam / (m : ℝ) : ℝ) : ℂ) * s + (mu + (k : ℂ)) / (m : ℂ)))⁻¹) = _
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2
    push_cast
    ring
  rw [hprod_fin, hprod_eq, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hadm.gamma_isAdmissible.conductor_pos.le
      (Real.rpow_nonneg hm_pos.le lam) (-s),
    ← Complex.cpow_mul_ofReal_nonneg hm_pos.le lam (-s), Complex.ofReal_natCast m,
    multFormulaConst_def, multFormulaConst_def]
  have hcpow :
      (m : ℂ) ^ ((lam : ℂ) * -s) * (m : ℂ) ^ ((lam : ℂ) * s + mu - 1 / 2) =
        (m : ℂ) ^ (mu - 1 / 2) := by
    rw [← Complex.cpow_add _ _ hm_ne]
    congr 1
    ring
  calc (rg.gamma.conductor : ℂ) ^ (-s) * (m : ℂ) ^ ((lam : ℂ) * -s) *
          (((m : ℂ) ^ ((lam : ℂ) * s + mu - 1 / 2) *
              (2 * Real.pi : ℂ) ^ ((1 - (m : ℂ)) / 2) *
              (Complex.Gamma ((lam : ℂ) * s + mu))⁻¹) *
            (rest.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod)
      = ((m : ℂ) ^ ((lam : ℂ) * -s) * (m : ℂ) ^ ((lam : ℂ) * s + mu - 1 / 2)) *
          (2 * Real.pi : ℂ) ^ ((1 - (m : ℂ)) / 2) *
          ((rg.gamma.conductor : ℂ) ^ (-s) *
            ((Complex.Gamma ((lam : ℂ) * s + mu))⁻¹ *
              (rest.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod)) := by ring
    _ = _ := by rw [hcpow]

private lemma exists_reduced_shift_step (n : ℕ) :
    ∀ (lam : ℝ) (mu : ℂ) (M : Multiset (ℝ × ℂ)) (g₀ : GammaFactor) (κ : ℝ)
      (rg : RationalGammaFactor),
      0 < lam → 0 ≤ mu.re → Nat.floor mu.re ≤ n → 0 < κ → rg.leadCoeff = (κ : ℂ) →
      rg.gamma.factors = (lam, mu) ::ₘ M →
      (∀ z : ℂ, (rg.gamma.eval z)⁻¹ = polyFactor rg z * (g₀.eval z)⁻¹) →
      ∃ (mu' : ℂ) (κ' : ℝ) (rg' : RationalGammaFactor),
        0 ≤ mu'.re ∧ mu'.re < 1 ∧ 0 < κ' ∧ rg'.leadCoeff = (κ' : ℂ) ∧
        rg'.poles = rg.poles ∧
        rg'.gamma.omega = rg.gamma.omega ∧
        rg'.gamma.conductor = rg.gamma.conductor ∧
        rg'.gamma.factors = (lam, mu') ::ₘ M ∧
        FormulaReachable rg rg' ∧
        ∀ z : ℂ, (rg'.gamma.eval z)⁻¹ = polyFactor rg' z * (g₀.eval z)⁻¹ := by
  induction n with
  | zero =>
    intro lam mu M g₀ κ rg _ hmu hfl hκ hlead hf hinv
    have hlt : mu.re < 1 := Nat.floor_eq_zero.mp (Nat.eq_zero_of_le_zero hfl)
    exact ⟨mu, κ, rg, hmu, hlt, hκ, hlead, rfl, rfl, rfl, hf, FormulaReachable.refl rg, hinv⟩
  | succ n ih =>
    intro lam mu M g₀ κ rg hlam hmu hfl hκ hlead hf hinv
    by_cases hlt : mu.re < 1
    · exact ⟨mu, κ, rg, hmu, hlt, hκ, hlead, rfl, rfl, rfl, hf, FormulaReachable.refl rg, hinv⟩
    · push Not at hlt
      let rg₁ : RationalGammaFactor :=
        { leadCoeff := (lam : ℂ) * rg.leadCoeff
          zeros := ((1 - mu) / (lam : ℂ)) ::ₘ rg.zeros
          poles := rg.poles
          gamma := { omega := rg.gamma.omega
                     conductor := rg.gamma.conductor
                     factors := (lam, mu - 1) ::ₘ M } }
      have hstep : FactExpandStep rg rg₁ :=
        (factExpandStep_def rg rg₁).mpr
          ⟨lam, mu, M, hlam, hlt, hf, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hinv₁ : ∀ z : ℂ, (rg₁.gamma.eval z)⁻¹ = polyFactor rg₁ z * (g₀.eval z)⁻¹ :=
        inv_eval_of_factExpandStep hstep g₀ hinv
      have hfl₁ : Nat.floor (mu - 1).re ≤ n := by
        rw [Complex.sub_re, Complex.one_re, Nat.floor_sub_one]
        omega
      have hlead₁ : rg₁.leadCoeff = ((lam * κ : ℝ) : ℂ) := by
        dsimp [rg₁]
        rw [hlead, Complex.ofReal_mul]
      obtain ⟨mu', κ', rg', hmu', hlt', hκ', hlead', hp', hω', hQ', hf', hreach', hinv'⟩ :=
        ih lam (mu - 1) M g₀ (lam * κ) rg₁ hlam (by simp; linarith) hfl₁ (mul_pos hlam hκ)
          hlead₁ rfl hinv₁
      have hfstep : FormulaStep rg rg₁ :=
        (formulaStep_def rg rg₁).mpr (Or.inr (Or.inr (Or.inl hstep)))
      exact ⟨mu', κ', rg', hmu', hlt', hκ', hlead', hp', hω', hQ', hf',
        hfstep.head_formulaReachable hreach', hinv'⟩

private noncomputable def unreducedCount (g : GammaFactor) : ℕ :=
  (g.factors.map fun p : ℝ × ℂ ↦ if p.2.re < 1 then 0 else 1).sum

private lemma unreducedCount_eq_zero_of_isReduced {g : GammaFactor} (hred : g.IsReduced) :
    unreducedCount g = 0 := by
  have hall : ∀ p ∈ g.factors, p.2.re < 1 := fun p hp ↦ hred.shift_re_lt_one hp
  dsimp [unreducedCount]
  generalize g.factors = m at hall
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    simp [hall p (Multiset.mem_cons_self _ _), ih fun q hq ↦ hall q (Multiset.mem_cons_of_mem hq)]

/-- Every admissible `GammaFactor` $g$ can be transformed by repeated expanding factorial steps
into a reduced admissible `GammaFactor` (`GammaFactor.IsReduced`) with positive real leading
coefficient $\kappa > 0$ and unchanged $\omega$, maintaining
`(rg'.gamma.eval z)⁻¹ = polyFactor rg' z * (g.eval z)⁻¹` identically on $\mathbb{C}$ (and
returning `ofGammaFactor g` unchanged when $g$ is already reduced). -/
theorem exists_reduced_of_gammaFactor {g : GammaFactor} (hg : g.IsAdmissible) :
    ∃ (κ : ℝ) (rg' : RationalGammaFactor),
      0 < κ ∧ rg'.leadCoeff = (κ : ℂ) ∧
      rg'.IsAdmissible ∧ rg'.gamma.IsReduced ∧ rg'.poles = 0 ∧
      rg'.gamma.omega = g.omega ∧
      (g.IsReduced → rg' = RationalGammaFactor.ofGammaFactor g) ∧
      FormulaReachable (RationalGammaFactor.ofGammaFactor g) rg' ∧
      ∀ z : ℂ, (rg'.gamma.eval z)⁻¹ = polyFactor rg' z * (g.eval z)⁻¹ := by
  have hgen :
      ∀ (k : ℕ) (κ : ℝ) (rg : RationalGammaFactor),
        0 < κ → rg.leadCoeff = (κ : ℂ) → rg.IsAdmissible → rg.poles = 0 →
        rg.gamma.omega = g.omega → unreducedCount rg.gamma ≤ k →
        (∀ z : ℂ, (rg.gamma.eval z)⁻¹ = polyFactor rg z * (g.eval z)⁻¹) →
        ∃ (κ' : ℝ) (rg' : RationalGammaFactor),
          0 < κ' ∧ rg'.leadCoeff = (κ' : ℂ) ∧
          rg'.IsAdmissible ∧ rg'.gamma.IsReduced ∧ rg'.poles = 0 ∧
          rg'.gamma.omega = g.omega ∧
          (unreducedCount rg.gamma = 0 → rg' = rg) ∧
          FormulaReachable rg rg' ∧
          ∀ z : ℂ, (rg'.gamma.eval z)⁻¹ = polyFactor rg' z * (g.eval z)⁻¹ := by
    intro k
    induction k with
    | zero =>
      intro κ rg hκ hlead hadm hp hω hcnt hinv
      refine ⟨κ, rg, hκ, hlead, hadm,
        (GammaFactor.isReduced_def _).mpr ⟨hadm.gamma_isAdmissible, fun p hmem ↦ ?_⟩,
        hp, hω, fun _ ↦ rfl, FormulaReachable.refl rg, hinv⟩
      by_contra hge
      have hge1 : 1 ≤ unreducedCount rg.gamma := by
        obtain ⟨M, hf⟩ := Multiset.exists_cons_of_mem hmem
        simp [unreducedCount, hf, hge]
      omega
    | succ k ih =>
      intro κ rg hκ hlead hadm hp hω hcnt hinv
      by_cases h0 : unreducedCount rg.gamma = 0
      · exact ih κ rg hκ hlead hadm hp hω (h0 ▸ Nat.zero_le k) hinv
      · have hex : ∃ p ∈ rg.gamma.factors, ¬ p.2.re < 1 := by
          by_contra hall
          push Not at hall
          apply h0
          dsimp [unreducedCount]
          generalize rg.gamma.factors = m at hall
          induction m using Multiset.induction_on with
          | empty => simp
          | cons q M ihM =>
            simp [hall q (Multiset.mem_cons_self _ _),
              ihM fun r hr ↦ hall r (Multiset.mem_cons_of_mem hr)]
        obtain ⟨p, hpmem, hpge⟩ := hex
        obtain ⟨M, hf⟩ := Multiset.exists_cons_of_mem hpmem
        obtain ⟨mu', κ₁, rg₁, hmu', hlt', hκ₁, hlead₁, hp₁, hω₁, _, hf₁, hreach₁, hinv₁⟩ :=
          exists_reduced_shift_step (Nat.floor p.2.re) p.1 p.2 M g κ rg
            (hadm.gamma_isAdmissible.scale_pos hpmem)
            (hadm.gamma_isAdmissible.shift_re_nonneg hpmem) le_rfl hκ hlead hf hinv
        have hadm₁ : rg₁.IsAdmissible := FormulaReachable.isAdmissible hreach₁ hadm
        have hcnt₁ : unreducedCount rg₁.gamma ≤ k := by
          have h1 : unreducedCount rg.gamma =
              (M.map fun q : ℝ × ℂ ↦ if q.2.re < 1 then 0 else 1).sum + 1 := by
            simp [unreducedCount, hf, hpge, Nat.add_comm]
          have h2 : unreducedCount rg₁.gamma =
              (M.map fun q : ℝ × ℂ ↦ if q.2.re < 1 then 0 else 1).sum := by
            simp [unreducedCount, hf₁, hlt']
          omega
        obtain ⟨κ', rg', hκ', hlead', hadm', hred', hp', hω', _, hreach₂, hinv'⟩ :=
          ih κ₁ rg₁ hκ₁ hlead₁ hadm₁ (hp₁.trans hp) (hω₁.trans hω) hcnt₁ hinv₁
        exact ⟨κ', rg', hκ', hlead', hadm', hred', hp', hω',
          fun hcontr ↦ absurd hcontr h0, hreach₁.trans hreach₂, hinv'⟩
  obtain ⟨κ', rg', hκ', hlead', hadm', hred', hp', hω', hfixed, hreach', hinv'⟩ :=
    hgen (unreducedCount g) 1 (RationalGammaFactor.ofGammaFactor g) zero_lt_one (by simp)
      ((RationalGammaFactor.isAdmissible_ofGammaFactor_iff g).mpr hg) (by simp) (by simp) (by simp)
      (fun z ↦ by simp)
  exact ⟨κ', rg', hκ', hlead', hadm', hred', hp', hω',
    fun hred ↦ hfixed (by simpa using unreducedCount_eq_zero_of_isReduced hred), hreach', hinv'⟩

/-! ### 2. Exact Zero Multiplicity of `(g.eval s)⁻¹` -/

/-- Number of factors $(\lambda, \mu)$ in `g.factors` (counted with multiset multiplicity) for
which $\lambda z + \mu \in -\mathbb{N}$. -/
noncomputable def poleCount (g : GammaFactor) (z : ℂ) : ℕ := by
  classical
  exact (g.factors.filter fun p : ℝ × ℂ ↦ ∃ n : ℕ, (p.1 : ℂ) * z + p.2 = -(n : ℂ)).card

theorem poleCount_def (g : GammaFactor) (z : ℂ) :
    poleCount g z = by
      classical
      exact (g.factors.filter fun p : ℝ × ℂ ↦ ∃ n : ℕ, (p.1 : ℂ) * z + p.2 = -(n : ℂ)).card := by
  rfl

private lemma inv_Gamma_eq_prod_mul_inv_Gamma_add (n : ℕ) (w : ℂ) :
    (Complex.Gamma w)⁻¹ =
      (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) *
        (Complex.Gamma (w + ((n + 1 : ℕ) : ℂ)))⁻¹ := by
  induction n with
  | zero =>
    simpa using inv_Gamma_eq_mul_inv_Gamma_add_one w
  | succ n ih =>
    rw [ih, inv_Gamma_eq_mul_inv_Gamma_add_one (w + ((n + 1 : ℕ) : ℂ))]
    have harg : w + ((n + 1 : ℕ) : ℂ) + 1 = w + ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [harg, ← mul_assoc, ← Finset.prod_range_succ]

private lemma hasDerivAt_inv_Gamma_neg_natCast (n : ℕ) :
    ∃ L : ℂ, L ≠ 0 ∧ HasDerivAt (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) L (-(n : ℂ)) := by
  let g : ℂ → ℂ := fun w ↦
    (∏ j ∈ Finset.range n, (w + (j : ℂ))) * (Complex.Gamma (w + ((n + 1 : ℕ) : ℂ)))⁻¹
  have hg_diff : Differentiable ℂ g := by
    dsimp [g]
    refine Differentiable.mul ?_ (Complex.differentiable_one_div_Gamma.comp (by fun_prop))
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [Finset.prod_range_succ]
      exact ih.mul (by fun_prop)
  have hfactor : ∀ w : ℂ, (Complex.Gamma w)⁻¹ = (w + (n : ℂ)) * g w := by
    intro w
    rw [inv_Gamma_eq_prod_mul_inv_Gamma_add n w, Finset.prod_range_succ]
    dsimp [g]
    ring
  have hd : HasDerivAt (fun w : ℂ ↦ (w + (n : ℂ)) * g w) (g (-(n : ℂ))) (-(n : ℂ)) := by
    have h1 := ((hasDerivAt_id' (-(n : ℂ))).add_const (n : ℂ)).fun_mul
      (hg_diff (-(n : ℂ))).hasDerivAt
    simpa using h1
  refine ⟨g (-(n : ℂ)), ?_, ?_⟩
  · dsimp [g]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_) ?_
    · have hjlt : j < n := Finset.mem_range.mp hj
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.zero_re] at hre
      have : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hjlt
      linarith
    · have harg : -(n : ℂ) + ((n + 1 : ℕ) : ℂ) = 1 := by push_cast; ring
      rw [harg, Complex.Gamma_one, inv_one]
      exact one_ne_zero
  · simpa only [← funext hfactor] using hd

private lemma exists_tendsto_inv_Gamma_factor (lam : ℝ) (hlam : 0 < lam) (mu z : ℂ) :
    ∃ (k : ℕ) (L : ℂ),
      ((∃ n : ℕ, (lam : ℂ) * z + mu = -(n : ℂ)) ∧ k = 1 ∨
        (¬ ∃ n : ℕ, (lam : ℂ) * z + mu = -(n : ℂ)) ∧ k = 0) ∧
      L ≠ 0 ∧
      Tendsto (fun s : ℂ ↦ (Complex.Gamma ((lam : ℂ) * s + mu))⁻¹ / (s - z) ^ k)
        (𝓝[≠] z) (𝓝 L) := by
  by_cases hpole : ∃ n : ℕ, (lam : ℂ) * z + mu = -(n : ℂ)
  · obtain ⟨n, hn⟩ := hpole
    obtain ⟨L₀, hL₀, hd⟩ := hasDerivAt_inv_Gamma_neg_natCast n
    have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    refine ⟨1, (lam : ℂ) * L₀, Or.inl ⟨⟨n, hn⟩, rfl⟩, mul_ne_zero hlam_ne hL₀, ?_⟩
    have hslope := hd.tendsto_slope
    have hlin : Tendsto (fun s : ℂ ↦ (lam : ℂ) * s + mu) (𝓝[≠] z) (𝓝[≠] (-(n : ℂ))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun s : ℂ ↦ (lam : ℂ) * s + mu) := by fun_prop
        have ht := (hc.continuousAt (x := z)).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
        rwa [hn] at ht
      · filter_upwards [self_mem_nhdsWithin] with s hs
        intro heq
        apply hs
        have hsub : (lam : ℂ) * (s - z) = 0 := by
          calc (lam : ℂ) * (s - z) = ((lam : ℂ) * s + mu) - ((lam : ℂ) * z + mu) := by ring
            _ = 0 := by rw [heq, hn, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hlam_ne)
    have hcomp := (hslope.comp hlin).const_mul (lam : ℂ)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsz : s - z ≠ 0 := sub_ne_zero.mpr hs
    have hgam0 : (Complex.Gamma (-(n : ℂ)))⁻¹ = 0 := by
      rw [Complex.Gamma_neg_nat_eq_zero, inv_zero]
    have hw_diff : ((lam : ℂ) * s + mu) - (-(n : ℂ)) = (lam : ℂ) * (s - z) := by
      rw [← hn]; ring
    simp only [Function.comp_apply, slope_def_field, hgam0, sub_zero, hw_diff, pow_one]
    field_simp [hlam_ne, hsz]
  · refine ⟨0, (Complex.Gamma ((lam : ℂ) * z + mu))⁻¹, Or.inr ⟨hpole, rfl⟩, ?_, ?_⟩
    · refine inv_ne_zero fun h0 ↦ hpole ?_
      exact (Complex.Gamma_eq_zero_iff _).mp h0
    · have hc : Continuous (fun s : ℂ ↦ (Complex.Gamma ((lam : ℂ) * s + mu))⁻¹) :=
        Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)
      simpa using (hc.continuousAt (x := z)).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))

/-- For every admissible `GammaFactor` $g$ and $z \in \mathbb{C}$, the reciprocal $(g(s))^{-1}$
has a zero at $z$ of exact order `poleCount g z`. -/
theorem exists_tendsto_inv_eval_div_pow_ne_zero {g : GammaFactor} (hg : g.IsAdmissible) (z : ℂ) :
    ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun s : ℂ ↦ (g.eval s)⁻¹ / (s - z) ^ poleCount g z) (𝓝[≠] z) (𝓝 L) := by
  classical
  have hprod :
      ∀ (m : Multiset (ℝ × ℂ)), (∀ p ∈ m, 0 < p.1) →
        ∃ L : ℂ, L ≠ 0 ∧
          Tendsto
            (fun s : ℂ ↦
              (m.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod /
                (s - z) ^ (m.filter fun p : ℝ × ℂ ↦ ∃ n : ℕ, (p.1 : ℂ) * z + p.2 = -(n : ℂ)).card)
            (𝓝[≠] z) (𝓝 L) := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      intro _
      exact ⟨1, one_ne_zero, by simp⟩
    | @cons p M ih =>
      intro hm
      obtain ⟨k, L₁, hk, hL₁, ht₁⟩ :=
        exists_tendsto_inv_Gamma_factor p.1 (hm p (Multiset.mem_cons_self _ _)) p.2 z
      obtain ⟨L₂, hL₂, ht₂⟩ := ih fun q hq ↦ hm q (Multiset.mem_cons_of_mem hq)
      refine ⟨L₁ * L₂, mul_ne_zero hL₁ hL₂, ?_⟩
      have hcard :
          ((p ::ₘ M).filter fun q : ℝ × ℂ ↦ ∃ n : ℕ, (q.1 : ℂ) * z + q.2 = -(n : ℂ)).card =
            k + (M.filter fun q : ℝ × ℂ ↦ ∃ n : ℕ, (q.1 : ℂ) * z + q.2 = -(n : ℂ)).card := by
        rcases hk with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
        · simp [hp, Nat.add_comm]
        · simp [hp]
      rw [hcard]
      refine (ht₁.mul ht₂).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      simp only [Multiset.map_cons, Multiset.prod_cons, pow_add]
      ring
  obtain ⟨L_prod, hL_prod, ht_prod⟩ := hprod g.factors fun p hp ↦ hg.scale_pos hp
  have hQ_ne : (g.conductor : ℂ) ^ (-z) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hg.conductor_pos.ne')]
    exact Complex.exp_ne_zero _
  have ht_Q : Tendsto (fun s : ℂ ↦ (g.conductor : ℂ) ^ (-s)) (𝓝[≠] z)
      (𝓝 ((g.conductor : ℂ) ^ (-z))) := by
    have hc : Continuous (fun s : ℂ ↦ (g.conductor : ℂ) ^ (-s)) := by
      rw [show (fun s : ℂ ↦ (g.conductor : ℂ) ^ (-s)) = fun s ↦ Complex.exp
        (Complex.log (g.conductor : ℂ) * (-s)) from funext fun s ↦
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hg.conductor_pos.ne') _]
      fun_prop
    exact (hc.continuousAt (x := z)).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
  refine ⟨(g.conductor : ℂ) ^ (-z) * L_prod, mul_ne_zero hQ_ne hL_prod, ?_⟩
  rw [poleCount_def]
  refine (ht_Q.mul ht_prod).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  rw [GammaFactor.inv_eval_eq_prod]
  ring

/-- If two admissible Gamma factors $g_1, g_2$ satisfy $(g_1(s))^{-1} = \phi(s) (g_2(s))^{-1}$
near $z \in \mathbb{C}$ with $\phi$ continuous and nonzero at $z$, then
`poleCount g₁ z = poleCount g₂ z`. -/
theorem poleCount_eq_of_eventually_ratio_ne_zero {g₁ g₂ : GammaFactor}
    (hg₁ : g₁.IsAdmissible) (hg₂ : g₂.IsAdmissible) {z : ℂ} {φ : ℂ → ℂ}
    (hφ_cont : ContinuousAt φ z) (hφ_ne : φ z ≠ 0)
    (heq : ∀ᶠ s in 𝓝[≠] z, (g₁.eval s)⁻¹ = φ s * (g₂.eval s)⁻¹) :
    poleCount g₁ z = poleCount g₂ z := by
  have hlt_imp : ∀ {a b : GammaFactor}, a.IsAdmissible → b.IsAdmissible →
      ∀ {ψ : ℂ → ℂ}, ContinuousAt ψ z → ψ z ≠ 0 →
      (∀ᶠ s in 𝓝[≠] z, (a.eval s)⁻¹ = ψ s * (b.eval s)⁻¹) →
      poleCount a z ≤ poleCount b z := by
    intro a b ha hb ψ hψ_cont hψ_ne hab
    by_contra hgt
    push Not at hgt
    obtain ⟨La, _, hta⟩ := exists_tendsto_inv_eval_div_pow_ne_zero ha z
    obtain ⟨Lb, hLb, htb⟩ := exists_tendsto_inv_eval_div_pow_ne_zero hb z
    have htψ : Tendsto ψ (𝓝[≠] z) (𝓝 (ψ z)) :=
      hψ_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
    have hpow0 : Tendsto (fun s : ℂ ↦ (s - z) ^ (poleCount a z - poleCount b z)) (𝓝[≠] z)
        (𝓝 0) := by
      have hc : Continuous (fun s : ℂ ↦ (s - z) ^ (poleCount a z - poleCount b z)) := by fun_prop
      have ht := (hc.continuousAt (x := z)).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
      rwa [sub_self, zero_pow (Nat.sub_ne_zero_iff_lt.mpr hgt)] at ht
    have hprod0 :
        Tendsto (fun s : ℂ ↦ ((a.eval s)⁻¹ / (s - z) ^ poleCount a z) *
          (s - z) ^ (poleCount a z - poleCount b z)) (𝓝[≠] z) (𝓝 0) := by
      simpa using hta.mul hpow0
    have hprod_ne :
        Tendsto (fun s : ℂ ↦ ψ s * ((b.eval s)⁻¹ / (s - z) ^ poleCount b z))
          (𝓝[≠] z) (𝓝 (ψ z * Lb)) := htψ.mul htb
    have hsame :
        (fun s : ℂ ↦ ((a.eval s)⁻¹ / (s - z) ^ poleCount a z) *
          (s - z) ^ (poleCount a z - poleCount b z)) =ᶠ[𝓝[≠] z]
          fun s : ℂ ↦ ψ s * ((b.eval s)⁻¹ / (s - z) ^ poleCount b z) := by
      filter_upwards [self_mem_nhdsWithin, hab] with s hs habs
      have hsz : s - z ≠ 0 := sub_ne_zero.mpr hs
      have hpow : (s - z) ^ poleCount a z =
          (s - z) ^ poleCount b z * (s - z) ^ (poleCount a z - poleCount b z) := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le]
      rw [habs, hpow, ← div_div]
      field_simp [hsz]
    exact mul_ne_zero hψ_ne hLb (tendsto_nhds_unique (hprod_ne.congr' hsame.symm) hprod0)
  refine le_antisymm (hlt_imp hg₁ hg₂ hφ_cont hφ_ne heq) ?_
  refine hlt_imp hg₂ hg₁ (hφ_cont.inv₀ hφ_ne) (inv_ne_zero hφ_ne) ?_
  have hev_ne : ∀ᶠ s in 𝓝[≠] z, φ s ≠ 0 :=
    (hφ_cont.eventually_ne hφ_ne).filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))
  filter_upwards [heq, hev_ne] with s hs hφs
  simp only [Pi.inv_apply]
  rw [hs, inv_mul_cancel_left₀ hφs]

end Papers.arxiv_2603_13889
