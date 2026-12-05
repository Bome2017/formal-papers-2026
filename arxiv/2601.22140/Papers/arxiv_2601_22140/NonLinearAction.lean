module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.Operators
public import Papers.arxiv_2601_22140.KMSOperators
public import Papers.arxiv_2601_22140.QuantumAction
public import Papers.arxiv_2601_22140.Jets

/-!
# Complete Non-Linear Quantum Schwinger–Keldysh Effective Action

Formalizes the complete dissipative Lagrangian and $\mathcal{O}(B_a^5)$ Taylor expansions in
Sec. 3.2 of `arXiv:2601.22140v1` (`main.tex:900–1078`).

## Main declarations

* `dissLagrangianFromL2`, `dissLagrangianFromL2Alt`, `dissLagrangian`,
  `dissLagrangianFromL2_eq_alt_mod_dt`, `dissLagrangianFromL2_eq_dissLagrangian_mod_dt`:
  two-piece complete dissipative Lagrangian canceling classical-EOM and diagonal-shift
  obstructions (`eq (904–980)`).
* `dissLagrangian_kms`, `dissLagrangian_kms_of_sign`, `dissLagrangian_u1`,
  `dissLagrangian_diagShift`, `dissLagrangian_imag_nonneg_coeff_zero`: exact KMS, $U(1)$, and
  diagonal shift invariance plus leading-order unitarity positivity (`eq (984–996)`).
* `isAsymptoticallyStaticFormal_raMul`, `isAsymptoticallyStaticFormal_raSmul`,
  `isAsymptoticallyStaticFormal_jetToRA_r`, `isAsymptoticallyStaticFormal_jetToRA_a`,
  `isAsymptoticallyStaticFormal_polyJet`, `isAsymptoticallyStaticFormal_polyToRA`:
  asymptotic-staticity preservation for $(r, a)$ algebra, Taylor jets, and polynomials.
* `quantumLagrangian`, `polyQuantumLagrangian`, `polyQuantumLagrangian_kms`,
  `polyQuantumLagrangian_kms_of_sign`, `polyQuantumLagrangian_kms_parity`,
  `polyQuantumLagrangian_kms_nonvacuous`, `quantumLagrangian_kms`,
  `quantumLagrangian_kms_of_sign`, `quantumLagrangian_kms_of_jet`, `quantumLagrangianExpand4`,
  `quantumLagrangian_expand_ba4`, `coeff_lt_four_quantumLagrangian_eq_expand4`,
  `quantumLagrangian_eq_expand4`, `quantumLagrangianMuD2Expand4`,
  `quantumLagrangianExpand4_eq_mu_D2_mod_dt`: full quantum action, $T/PT/CT/CPT$ KMS
  invariance, and $\mathcal{O}(B_a^5)$ expansions in $B_{rt}$ and $\mu, \mathfrak{D}_2$
  (`eq (1000–1066)`).
-/

namespace Papers.arxiv_2601_22140

open Complex PowerSeries
open scoped Nat

section CompleteQuantumAction

public section

/-- Two-term $\mathfrak{L}_2$ dissipative Lagrangian matching `eq (904)` + `eq (955)`:
$\mathfrak{L}_2[\tfrac{1}{\beta}\sigma(B_t) B^i, \mathfrak{D} B_i] +
\mathfrak{L}_2[\tfrac{-1}{2\beta}\mathfrak{D}\sigma(B_t), B^i B_i]$. -/
@[expose] noncomputable def dissLagrangianFromL2 {d : ℕ} (β : ℂ)
    (σ : RAFieldPair (FormalField d)) (s : FormalSKFields d) : FormalField d :=
  ∑ i : Fin d,
    (L2_op β (raSmul (1 / β) (raMul σ (formalBi s i))) (raMap (D_op β) (formalBi s i)) +
      L2_op β (raSmul (-1 / (2 * β)) (raMap (D_op β) σ))
        (raMul (formalBi s i) (formalBi s i)))

/-- Variant `eq (972)` with $\mathfrak{D}$ acting on $B^i B_i$ in the second slot:
$\mathfrak{L}_2[\tfrac{1}{\beta}\sigma(B_t) B^i, \mathfrak{D} B_i] +
\mathfrak{L}_2[\tfrac{-1}{2\beta}\sigma(B_t), \mathfrak{D}(B^i B_i)]$. -/
@[expose] noncomputable def dissLagrangianFromL2Alt {d : ℕ} (β : ℂ)
    (σ : RAFieldPair (FormalField d)) (s : FormalSKFields d) : FormalField d :=
  ∑ i : Fin d,
    L2_op β (raSmul (1 / β) (raMul σ (formalBi s i))) (raMap (D_op β) (formalBi s i)) +
    L2_op β (raSmul (-1 / (2 * β)) σ)
      (raMap (D_op β) (raSum Finset.univ fun i ↦ raMul (formalBi s i) (formalBi s i)))

/-- Simplified complete dissipative Lagrangian (`eq (973–980)`):
$\sigma_r B^i_a (\tfrac{i}{\beta}\mathfrak{D} B_{ai} - \partial_t B_{ri}) +
\tfrac{i}{\beta} B^i_r (\sigma_a \mathfrak{D} B_{ai} - \mathfrak{D}\sigma_a B_{ai}) -
\tfrac{\hbar^2}{8}\partial_t\sigma_a B^i_a B_{ai}$. -/
@[expose] noncomputable def dissLagrangian {d : ℕ} (β : ℂ)
    (σ : RAFieldPair (FormalField d)) (s : FormalSKFields d) : FormalField d :=
  σ.r * ∑ i : Fin d, (formalBi s i).a *
      ((Complex.I / β) • D_op β (formalBi s i).a - dtFormal (formalBi s i).r) +
    (Complex.I / β) • ∑ i : Fin d, (formalBi s i).r *
      (σ.a * D_op β (formalBi s i).a - D_op β σ.a * (formalBi s i).a) -
    (1 / 8 : ℂ) • (hbar d * hbar d * (dtFormal σ.a *
      ∑ i : Fin d, (formalBi s i).a * (formalBi s i).a))

/-- Full quantum-complete Schwinger–Keldysh Lagrangian (`eq (1000–1012)`). -/
@[expose] noncomputable def quantumLagrangian {d : ℕ} (β : ℂ)
    (pJet sJet : FormalJet d) (s : FormalSKFields d) : FormalField d :=
  (jetToRA (formalBt s).a pJet).a + dissLagrangian β (jetToRA (formalBt s).a sJet) s

/-- Polynomial quantum-complete SK Lagrangian for polynomial pressure `p` and conductivity `σ`. -/
@[expose] noncomputable def polyQuantumLagrangian {d : ℕ} (β : ℂ)
    (p σ : Polynomial ℂ) (s : FormalSKFields d) : FormalField d :=
  (polyToRA p (formalBt s)).a + dissLagrangian β (polyToRA σ (formalBt s)) s

/-- $\mathcal{O}(B_a^5)$ expansion of `quantumLagrangian` in $B_{rt}$ (`eq (1016–1040)`). -/
@[expose] noncomputable def quantumLagrangianExpand4 {d : ℕ} (β : ℂ)
    (pJet sJet : FormalJet d) (s : FormalSKFields d) : FormalField d :=
  let bat := (formalBt s).a
  let bi (i : Fin d) := formalBi s i
  bat * pJet 1 -
    sJet 0 * ∑ i : Fin d, (bi i).a * dtFormal (bi i).r +
    (Complex.I / β) • (sJet 0 * ∑ i : Fin d, (bi i).a * D_op β (bi i).a) +
    (Complex.I / β) • ∑ i : Fin d, (bi i).r *
      (bat * sJet 1 * D_op β (bi i).a - (bi i).a * D_op β (bat * sJet 1)) +
    (1 / 24 : ℂ) • (hbar d ^ 2 * bat ^ 3 * pJet 3) -
    (1 / 8 : ℂ) • (hbar d ^ 2 * sJet 2 * bat ^ 2 *
      ∑ i : Fin d, (bi i).a * dtFormal (bi i).r) -
    (1 / 8 : ℂ) • (hbar d ^ 2 * dtFormal (sJet 1 * bat) *
      ∑ i : Fin d, (bi i).a * (bi i).a) +
    (Complex.I / (8 * β)) • (hbar d ^ 2 * sJet 2 * bat ^ 2 *
      ∑ i : Fin d, (bi i).a * D_op β (bi i).a) +
    (Complex.I / (24 * β)) • (hbar d ^ 2 * ∑ i : Fin d, (bi i).r *
      (bat ^ 3 * sJet 3 * D_op β (bi i).a - (bi i).a * D_op β (bat ^ 3 * sJet 3)))

/-- $\mathcal{O}(B_a^5)$ expansion expressed in $\mu = B_{rt}$ and $\mathfrak{D}_2$
(`eq (1042–1065)`). -/
@[expose] noncomputable def quantumLagrangianMuD2Expand4 {d : ℕ} (β : ℂ)
    (pJet sJet : FormalJet d) (s : FormalSKFields d) : FormalField d :=
  let bat := (formalBt s).a
  let bi (i : Fin d) := formalBi s i
  let gradSubE (i : Fin d) :=
    diFormal i (formalBt s).r - (diFormal i s.gaugeT.r - dtFormal (s.gaugeX i).r)
  bat * pJet 1 -
    sJet 0 * ∑ i : Fin d, (bi i).a * gradSubE i +
    (Complex.I / β) • (sJet 0 * ∑ i : Fin d, (bi i).a * D_op β (bi i).a) -
    (Complex.I / β) • ∑ i : Fin d, D2_op β (bi i).a (bat * sJet 1) * gradSubE i +
    (1 / 24 : ℂ) • (hbar d ^ 2 * bat ^ 3 * pJet 3) -
    (1 / 8 : ℂ) • (hbar d ^ 2 * sJet 2 * bat ^ 2 * ∑ i : Fin d, (bi i).a * gradSubE i) -
    (1 / 8 : ℂ) • (hbar d ^ 2 * dtFormal (sJet 1 * bat) *
      ∑ i : Fin d, (bi i).a * (bi i).a) +
    (Complex.I / (8 * β)) • (hbar d ^ 2 * sJet 2 * bat ^ 2 *
      ∑ i : Fin d, (bi i).a * D_op β (bi i).a) -
    (Complex.I / (24 * β)) • (hbar d ^ 2 * ∑ i : Fin d,
      D2_op β (bi i).a (bat ^ 3 * sJet 3) * gradSubE i)


/-! ### Asymptotic-staticity preservation for $(r, a)$ algebra and jets -/

private lemma isAsymptoticallyStaticFormal_aeval {d : ℕ} (q : Polynomial ℂ)
    {fr : FormalField d} (hfr : IsAsymptoticallyStaticFormal fr) :
    IsAsymptoticallyStaticFormal (Polynomial.aeval fr q) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add]
    exact isAsymptoticallyStaticFormal_add h₁ h₂
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    exact isAsymptoticallyStaticFormal_mul (isAsymptoticallyStaticFormal_algebraMap a)
      (isAsymptoticallyStaticFormal_pow n hfr)

/-- Asymptotic-staticity preservation under the $(r, a)$ product `raMul`. -/
theorem isAsymptoticallyStaticFormal_raMul {d : ℕ} {p q : RAFieldPair (FormalField d)}
    (hpr : IsAsymptoticallyStaticFormal p.r) (hpa : IsAsymptoticallyStaticFormal p.a)
    (hqr : IsAsymptoticallyStaticFormal q.r) (hqa : IsAsymptoticallyStaticFormal q.a) :
    IsAsymptoticallyStaticFormal (raMul p q).r ∧
      IsAsymptoticallyStaticFormal (raMul p q).a := by
  refine ⟨?_, ?_⟩
  · rw [raMul_r, mul_assoc (hbar d) (hbar d)]
    exact isAsymptoticallyStaticFormal_add (isAsymptoticallyStaticFormal_mul hpr hqr)
      (isAsymptoticallyStaticFormal_smul _ (isAsymptoticallyStaticFormal_hbar_mul
        (isAsymptoticallyStaticFormal_hbar_mul (isAsymptoticallyStaticFormal_mul hpa hqa))))
  · rw [raMul_a]
    exact isAsymptoticallyStaticFormal_add (isAsymptoticallyStaticFormal_mul hpr hqa)
      (isAsymptoticallyStaticFormal_mul hpa hqr)

/-- Asymptotic-staticity preservation under componentwise `ℂ`-scalar multiplication `raSmul`. -/
theorem isAsymptoticallyStaticFormal_raSmul {d : ℕ} (c : ℂ)
    {p : RAFieldPair (FormalField d)}
    (hpr : IsAsymptoticallyStaticFormal p.r) (hpa : IsAsymptoticallyStaticFormal p.a) :
    IsAsymptoticallyStaticFormal (raSmul c p).r ∧
      IsAsymptoticallyStaticFormal (raSmul c p).a :=
  ⟨isAsymptoticallyStaticFormal_smul c hpr, isAsymptoticallyStaticFormal_smul c hpa⟩

private lemma coeff_jetToRA_r {d : ℕ} (fa : FormalField d) (F : FormalJet d) (n : ℕ) :
    PowerSeries.coeff n (jetToRA fa F).r =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (1 / ((2 * k)! : ℂ) * (1 / 2 : ℂ) ^ (2 * k)) •
          PowerSeries.coeff (n - 2 * k) (fa ^ (2 * k) * F (2 * k)) :=
  PowerSeries.coeff_mk n fun m ↦
    ∑ k ∈ Finset.range (m / 2 + 1),
      (1 / ((2 * k)! : ℂ) * (1 / 2 : ℂ) ^ (2 * k)) •
        PowerSeries.coeff (m - 2 * k) (fa ^ (2 * k) * F (2 * k))

private lemma coeff_jetToRA_a {d : ℕ} (fa : FormalField d) (F : FormalJet d) (n : ℕ) :
    PowerSeries.coeff n (jetToRA fa F).a =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (1 / ((2 * k + 1)! : ℂ) * (1 / 2 : ℂ) ^ (2 * k)) •
          PowerSeries.coeff (n - 2 * k) (fa ^ (2 * k + 1) * F (2 * k + 1)) :=
  PowerSeries.coeff_mk n fun m ↦
    ∑ k ∈ Finset.range (m / 2 + 1),
      (1 / ((2 * k + 1)! : ℂ) * (1 / 2 : ℂ) ^ (2 * k)) •
        PowerSeries.coeff (m - 2 * k) (fa ^ (2 * k + 1) * F (2 * k + 1))

/-- Asymptotic-staticity preservation for the $r$-component of a non-linear Taylor jet
`(jetToRA fa F).r`. -/
theorem isAsymptoticallyStaticFormal_jetToRA_r {d : ℕ} {fa : FormalField d}
    {F : FormalJet d} (hfa : IsAsymptoticallyStaticFormal fa)
    (hF : ∀ k : ℕ, IsAsymptoticallyStaticFormal (F (2 * k))) :
    IsAsymptoticallyStaticFormal (jetToRA fa F).r := by
  intro n
  rw [coeff_jetToRA_r]
  refine isAsymptoticallyStatic_sum _ _ fun k _ ↦ isAsymptoticallyStatic_smul _ ?_
  exact isAsymptoticallyStaticFormal_mul (isAsymptoticallyStaticFormal_pow (2 * k) hfa)
    (hF k) (n - 2 * k)

/-- Asymptotic-staticity preservation for the $a$-component of a non-linear Taylor jet
`(jetToRA fa F).a`. -/
theorem isAsymptoticallyStaticFormal_jetToRA_a {d : ℕ} {fa : FormalField d}
    {F : FormalJet d} (hfa : IsAsymptoticallyStaticFormal fa)
    (hF : ∀ k : ℕ, IsAsymptoticallyStaticFormal (F (2 * k + 1))) :
    IsAsymptoticallyStaticFormal (jetToRA fa F).a := by
  intro n
  rw [coeff_jetToRA_a]
  refine isAsymptoticallyStatic_sum _ _ fun k _ ↦ isAsymptoticallyStatic_smul _ ?_
  exact isAsymptoticallyStaticFormal_mul (isAsymptoticallyStaticFormal_pow (2 * k + 1) hfa)
    (hF k) (n - 2 * k)

/-- Asymptotic-staticity preservation for polynomial Taylor jets `polyJet p fr k`. -/
theorem isAsymptoticallyStaticFormal_polyJet {d : ℕ} (p : Polynomial ℂ)
    {fr : FormalField d} (hfr : IsAsymptoticallyStaticFormal fr) (k : ℕ) :
    IsAsymptoticallyStaticFormal (polyJet p fr k) :=
  isAsymptoticallyStaticFormal_aeval (Polynomial.derivative^[k] p) hfr

/-- Asymptotic-staticity preservation for both $(r, a)$ components of `polyToRA p f`. -/
theorem isAsymptoticallyStaticFormal_polyToRA {d : ℕ} (p : Polynomial ℂ)
    {f : RAFieldPair (FormalField d)}
    (hr : IsAsymptoticallyStaticFormal f.r) (ha : IsAsymptoticallyStaticFormal f.a) :
    IsAsymptoticallyStaticFormal (polyToRA p f).r ∧
      IsAsymptoticallyStaticFormal (polyToRA p f).a :=
  ⟨isAsymptoticallyStaticFormal_jetToRA_r ha
      (fun k ↦ isAsymptoticallyStaticFormal_polyJet p hr (2 * k)),
    isAsymptoticallyStaticFormal_jetToRA_a ha
      (fun k ↦ isAsymptoticallyStaticFormal_polyJet p hr (2 * k + 1))⟩

/-! ### Complete dissipative Lagrangian and KMS / shift invariances (`eq (904–996)`) -/

/-- Equivalence modulo $\partial_t(\dots)$ between the two $\mathfrak{L}_2$ dissipative
formulations `dissLagrangianFromL2` (`eq (904, 955)`) and `dissLagrangianFromL2Alt`
(`eq (972)`). -/
theorem dissLagrangianFromL2_eq_alt_mod_dt {d : ℕ} {β : ℂ} (hβ : β ≠ 0)
    (σ : RAFieldPair (FormalField d)) (s : FormalSKFields d)
    (hσ_r : IsAsymptoticallyStaticFormal σ.r) (hσ_a : IsAsymptoticallyStaticFormal σ.a)
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv (dissLagrangianFromL2 β σ s - dissLagrangianFromL2Alt β σ s) := by
  have hsum :
      raMap (D_op β) (raSum Finset.univ fun i ↦ raMul (formalBi s i) (formalBi s i)) =
        raSum Finset.univ fun i ↦ raMap (D_op β) (raMul (formalBi s i) (formalBi s i)) := by
    refine RAFieldPair.ext ?_ ?_ <;> simp [map_sum]
  rw [dissLagrangianFromL2, dissLagrangianFromL2Alt, hsum, L2_op_sum_right, Finset.sum_add_distrib]
  have hcancel :
      (∑ i : Fin d, L2_op β (raSmul (1 / β) (raMul σ (formalBi s i)))
          (raMap (D_op β) (formalBi s i)) +
        ∑ i : Fin d, L2_op β (raSmul (-1 / (2 * β)) (raMap (D_op β) σ))
          (raMul (formalBi s i) (formalBi s i))) -
        (∑ i : Fin d, L2_op β (raSmul (1 / β) (raMul σ (formalBi s i)))
            (raMap (D_op β) (formalBi s i)) +
          ∑ i : Fin d, L2_op β (raSmul (-1 / (2 * β)) σ)
            (raMap (D_op β) (raMul (formalBi s i) (formalBi s i)))) =
        ∑ i : Fin d,
          (L2_op β (raSmul (-1 / (2 * β)) (raMap (D_op β) σ))
              (raMul (formalBi s i) (formalBi s i)) -
            L2_op β (raSmul (-1 / (2 * β)) σ)
              (raMap (D_op β) (raMul (formalBi s i) (formalBi s i)))) := by
    rw [show ∀ a b c : FormalField d, (a + b) - (a + c) = b - c by intros; abel,
      ← Finset.sum_sub_distrib]
  rw [hcancel]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty => exact isDtTotalDeriv_zero
  | insert i fs hi ih =>
    rw [Finset.sum_insert hi]
    refine isDtTotalDeriv_add ?_ ih
    set g := raMul (formalBi s i) (formalBi s i)
    have hg : IsAsymptoticallyStaticFormal g.r ∧ IsAsymptoticallyStaticFormal g.a :=
      isAsymptoticallyStaticFormal_raMul (hbi_r i) (hbi_a i) (hbi_r i) (hbi_a i)
    have hcoeff : (-1 / (2 * β) : ℂ) = -(1 / 2 : ℂ) * β⁻¹ := by field_simp [hβ]
    have hpair :
        L2_op β (raSmul (-1 / (2 * β)) (raMap (D_op β) σ)) g -
            L2_op β (raSmul (-1 / (2 * β)) σ) (raMap (D_op β) g) =
          (-(1 / 2 : ℂ) * β⁻¹) •
            (Complex.I • (g.a * D_op β σ.a - σ.a * D_op β g.a) -
              (D_op β σ.a * sfTDiv β g.r - σ.a * sfTDiv β (D_op β g.r)) -
              (g.a * sfTDiv β (D_op β σ.r) - D_op β g.a * sfTDiv β σ.r)) := by
      rw [hcoeff]
      simp only [L2_op_def, raSmul_r, raSmul_a, raMap_r, raMap_a, map_smul, smul_sub,
        smul_mul_assoc, mul_smul_comm, smul_comm Complex.I (-(1 / 2 : ℂ) * β⁻¹)]
      rw [mul_comm (D_op β σ.a) g.a]
      abel
    rw [hpair]
    refine isDtTotalDeriv_smul _ (isDtTotalDeriv_sub (isDtTotalDeriv_sub
      (isDtTotalDeriv_smul _ (sub_D_op_isDtTotalDeriv β σ.a g.a hσ_a hg.2)) ?_) ?_)
    · have h1 : D_op β σ.a * sfTDiv β g.r - σ.a * sfTDiv β (D_op β g.r) =
          D_op β σ.a * sfTDiv β g.r - σ.a * D_op β (sfTDiv β g.r) := by
        rw [sfTDiv_comp_D_op, D_op_comp_sfTDiv]
      rw [h1, show D_op β σ.a * sfTDiv β g.r - σ.a * D_op β (sfTDiv β g.r) =
          -(σ.a * D_op β (sfTDiv β g.r) - sfTDiv β g.r * D_op β σ.a) by ring]
      exact isDtTotalDeriv_neg
        (sub_D_op_isDtTotalDeriv β (sfTDiv β g.r) σ.a
          (isAsymptoticallyStaticFormal_sfTDiv β hg.1) hσ_a)
    · have h2 : g.a * sfTDiv β (D_op β σ.r) - D_op β g.a * sfTDiv β σ.r =
          g.a * D_op β (sfTDiv β σ.r) - D_op β g.a * sfTDiv β σ.r := by
        rw [sfTDiv_comp_D_op, D_op_comp_sfTDiv]
      rw [h2, mul_comm (D_op β g.a) (sfTDiv β σ.r)]
      exact sub_D_op_isDtTotalDeriv β (sfTDiv β σ.r) g.a
        (isAsymptoticallyStaticFormal_sfTDiv β hσ_r) hg.2

private lemma dissLagrangian_term_mod_dt {d : ℕ} {β : ℂ} (hβ : β ≠ 0)
    (σ b : RAFieldPair (FormalField d))
    (hσr : IsAsymptoticallyStaticFormal σ.r) (hσa : IsAsymptoticallyStaticFormal σ.a)
    (hbr : IsAsymptoticallyStaticFormal b.r) (hba : IsAsymptoticallyStaticFormal b.a) :
    IsDtTotalDeriv
      ((L2_op β (raSmul (1 / β) (raMul σ b)) (raMap (D_op β) b) +
          L2_op β (raSmul (-1 / (2 * β)) (raMap (D_op β) σ)) (raMul b b)) -
        (σ.r * (b.a * ((Complex.I / β) • D_op β b.a - dtFormal b.r)) +
          (Complex.I / β) • (b.r * (σ.a * D_op β b.a - D_op β σ.a * b.a)) -
          (1 / 8 : ℂ) • (hbar d * hbar d * (dtFormal σ.a * (b.a * b.a))))) := by
  let f1 := sfTDiv β (raMul σ b).r
  let f2 := sfTDiv β (raMul b b).r
  have hf1 : IsAsymptoticallyStaticFormal f1 :=
    isAsymptoticallyStaticFormal_sfTDiv β
      (isAsymptoticallyStaticFormal_raMul hσr hσa hbr hba).1
  have hf2 : IsAsymptoticallyStaticFormal f2 :=
    isAsymptoticallyStaticFormal_sfTDiv β
      (isAsymptoticallyStaticFormal_raMul hbr hba hbr hba).1
  have hibp1 : IsDtTotalDeriv (f1 * D_op β b.a - b.a * D_op β f1) :=
    sub_D_op_isDtTotalDeriv β b.a f1 hba hf1
  have hibp2 : IsDtTotalDeriv (f2 * D_op β σ.a - σ.a * D_op β f2) :=
    sub_D_op_isDtTotalDeriv β σ.a f2 hσa hf2
  have h1 :
      L2_op β (raSmul (1 / β) (raMul σ b)) (raMap (D_op β) b) =
        (Complex.I / β) • ((σ.r * b.a + σ.a * b.r) * D_op β b.a) -
          (1 / 2 : ℂ) • ((σ.r * b.a + σ.a * b.r) * dtFormal b.r) -
          (1 / 2 : ℂ) • (b.a * dtFormal (raMul σ b).r) -
          (1 / β) • (f1 * D_op β b.a - b.a * D_op β f1) := by
    rw [L2_op_smul_left, L2_op_def]
    simp only [raMap_r, raMap_a, raMul_a, sfTDiv_comp_D_op, mul_smul_comm, smul_add, smul_sub,
      smul_smul]
    rw [show (1 / β) * Complex.I = Complex.I / β by ring,
      show (1 / β) * (β / 2) = 1 / 2 by field_simp, mul_comm (D_op β b.a) f1,
      show D_op β f1 = (β / 2) • dtFormal (raMul σ b).r from D_op_comp_sfTDiv β _,
      mul_smul_comm, smul_smul, show (1 / β) * (β / 2) = 1 / 2 by field_simp]
    abel
  have h2 :
      L2_op β (raSmul (-1 / (2 * β)) (raMap (D_op β) σ)) (raMul b b) =
        -(Complex.I / β) • (D_op β σ.a * (b.r * b.a)) +
          (1 / 2 : ℂ) • (b.r * b.a * dtFormal σ.r) +
          (1 / 4 : ℂ) • (σ.a * dtFormal (raMul b b).r) +
          (1 / (2 * β)) • (f2 * D_op β σ.a - σ.a * D_op β f2) := by
    rw [L2_op_smul_left, L2_op_def]
    simp only [raMap_r, raMap_a, sfTDiv_comp_D_op]
    rw [show (raMul b b).a = (2 : ℂ) • (b.r * b.a) by
        rw [raMul_a, mul_comm b.a b.r]; module]
    change (-1 / (2 * β)) •
        (Complex.I • (D_op β σ.a * (2 : ℂ) • (b.r * b.a)) -
          (D_op β σ.a * f2 + (2 : ℂ) • (b.r * b.a) * ((β / 2) • dtFormal σ.r))) =
      -(Complex.I / β) • (D_op β σ.a * (b.r * b.a)) +
        (1 / 2 : ℂ) • (b.r * b.a * dtFormal σ.r) +
        (1 / 4 : ℂ) • (σ.a * dtFormal (raMul b b).r) +
        (1 / (2 * β)) • (f2 * D_op β σ.a - σ.a * D_op β f2)
    rw [show D_op β f2 = (β / 2) • dtFormal (raMul b b).r from D_op_comp_sfTDiv β _]
    simp only [smul_add, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    rw [show (-1 / (2 * β)) * (Complex.I * 2) = -(Complex.I / β) by ring,
      show (-1 / (2 * β)) * ((β / 2) * 2) = -(1 / 2 : ℂ) by field_simp,
      show (1 / (2 * β)) * (β / 2) = 1 / 4 by field_simp; norm_num,
      show (-1 / (2 * β) : ℂ) = -(1 / (2 * β)) by ring,
      mul_comm f2 (D_op β σ.a), neg_smul, neg_smul, neg_smul]
    abel
  have hdt_cancel :
      -(1 / 2 : ℂ) • ((σ.r * b.a + σ.a * b.r) * dtFormal b.r) -
          (1 / 2 : ℂ) • (b.a * dtFormal (raMul σ b).r) +
          (1 / 2 : ℂ) • (b.r * b.a * dtFormal σ.r) +
          (1 / 4 : ℂ) • (σ.a * dtFormal (raMul b b).r) -
        (-σ.r * (b.a * dtFormal b.r) -
          (1 / 8 : ℂ) • (hbar d * hbar d * (dtFormal σ.a * (b.a * b.a)))) = 0 := by
    simp only [raMul_r, map_add, map_smul, dtFormal_mul]
    simp only [add_mul, mul_add, smul_add, mul_smul_comm, smul_smul]
    norm_num [show (1 / 2 : ℂ) * (1 / 4 : ℂ) = 1 / 8 by norm_num,
      show (1 / 4 : ℂ) * (1 / 4 : ℂ) = 1 / 16 by norm_num]
    rw [show σ.r * (b.a * dtFormal b.r) =
        (16 * (1 / 16 : ℂ)) • (σ.r * (b.a * dtFormal b.r)) by norm_num,
      show (1 / 2 : ℂ) = 8 * (1 / 16 : ℂ) by norm_num,
      show (1 / 4 : ℂ) = 4 * (1 / 16 : ℂ) by norm_num,
      show (1 / 8 : ℂ) = 2 * (1 / 16 : ℂ) by norm_num]
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    ring
  have hI :
      (Complex.I / β) • ((σ.r * b.a + σ.a * b.r) * D_op β b.a) -
          (Complex.I / β) • (D_op β σ.a * (b.r * b.a)) -
        (σ.r * (b.a * ((Complex.I / β) • D_op β b.a)) +
          (Complex.I / β) • (b.r * (σ.a * D_op β b.a - D_op β σ.a * b.a))) = 0 := by
    simp only [add_mul, mul_sub, smul_add, smul_sub, mul_smul_comm]
    rw [show σ.r * b.a * D_op β b.a = σ.r * (b.a * D_op β b.a) by ring,
      show σ.a * b.r * D_op β b.a = b.r * (σ.a * D_op β b.a) by ring,
      show D_op β σ.a * (b.r * b.a) = b.r * (D_op β σ.a * b.a) by ring]
    abel
  have hdiff :
      (L2_op β (raSmul (1 / β) (raMul σ b)) (raMap (D_op β) b) +
          L2_op β (raSmul (-1 / (2 * β)) (raMap (D_op β) σ)) (raMul b b)) -
        (σ.r * (b.a * ((Complex.I / β) • D_op β b.a - dtFormal b.r)) +
          (Complex.I / β) • (b.r * (σ.a * D_op β b.a - D_op β σ.a * b.a)) -
          (1 / 8 : ℂ) • (hbar d * hbar d * (dtFormal σ.a * (b.a * b.a)))) =
        -(1 / β) • (f1 * D_op β b.a - b.a * D_op β f1) +
          (1 / (2 * β)) • (f2 * D_op β σ.a - σ.a * D_op β f2) := by
    rw [h1, h2]
    have hsplit :
        ((Complex.I / β) • ((σ.r * b.a + σ.a * b.r) * D_op β b.a) -
            (1 / 2 : ℂ) • ((σ.r * b.a + σ.a * b.r) * dtFormal b.r) -
            (1 / 2 : ℂ) • (b.a * dtFormal (raMul σ b).r) -
            (1 / β) • (f1 * D_op β b.a - b.a * D_op β f1) +
          (-(Complex.I / β) • (D_op β σ.a * (b.r * b.a)) +
            (1 / 2 : ℂ) • (b.r * b.a * dtFormal σ.r) +
            (1 / 4 : ℂ) • (σ.a * dtFormal (raMul b b).r) +
            (1 / (2 * β)) • (f2 * D_op β σ.a - σ.a * D_op β f2))) -
          (σ.r * (b.a * ((Complex.I / β) • D_op β b.a - dtFormal b.r)) +
            (Complex.I / β) • (b.r * (σ.a * D_op β b.a - D_op β σ.a * b.a)) -
            (1 / 8 : ℂ) • (hbar d * hbar d * (dtFormal σ.a * (b.a * b.a)))) =
        ((Complex.I / β) • ((σ.r * b.a + σ.a * b.r) * D_op β b.a) -
            (Complex.I / β) • (D_op β σ.a * (b.r * b.a)) -
            (σ.r * (b.a * ((Complex.I / β) • D_op β b.a)) +
              (Complex.I / β) • (b.r * (σ.a * D_op β b.a - D_op β σ.a * b.a)))) +
          (-(1 / 2 : ℂ) • ((σ.r * b.a + σ.a * b.r) * dtFormal b.r) -
            (1 / 2 : ℂ) • (b.a * dtFormal (raMul σ b).r) +
            (1 / 2 : ℂ) • (b.r * b.a * dtFormal σ.r) +
            (1 / 4 : ℂ) • (σ.a * dtFormal (raMul b b).r) -
            (-σ.r * (b.a * dtFormal b.r) -
              (1 / 8 : ℂ) • (hbar d * hbar d * (dtFormal σ.a * (b.a * b.a))))) +
          (-(1 / β) • (f1 * D_op β b.a - b.a * D_op β f1) +
            (1 / (2 * β)) • (f2 * D_op β σ.a - σ.a * D_op β f2)) := by
      simp only [mul_sub, neg_mul, neg_smul]
      abel
    rw [hsplit, hI, hdt_cancel, zero_add, zero_add]
  rw [hdiff]
  exact isDtTotalDeriv_add (isDtTotalDeriv_smul _ hibp1) (isDtTotalDeriv_smul _ hibp2)

/-- Equivalence modulo $\partial_t(\dots)$ between `dissLagrangianFromL2` and the simplified form
`dissLagrangian` (`eq (973–980)`). -/
theorem dissLagrangianFromL2_eq_dissLagrangian_mod_dt {d : ℕ} {β : ℂ} (hβ : β ≠ 0)
    (σ : RAFieldPair (FormalField d)) (s : FormalSKFields d)
    (hσ_r : IsAsymptoticallyStaticFormal σ.r) (hσ_a : IsAsymptoticallyStaticFormal σ.a)
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv (dissLagrangianFromL2 β σ s - dissLagrangian β σ s) := by
  have heq :
      dissLagrangianFromL2 β σ s - dissLagrangian β σ s =
        ∑ i : Fin d,
          ((L2_op β (raSmul (1 / β) (raMul σ (formalBi s i)))
              (raMap (D_op β) (formalBi s i)) +
            L2_op β (raSmul (-1 / (2 * β)) (raMap (D_op β) σ))
              (raMul (formalBi s i) (formalBi s i))) -
           (σ.r * ((formalBi s i).a *
              ((Complex.I / β) • D_op β (formalBi s i).a - dtFormal (formalBi s i).r)) +
            (Complex.I / β) • ((formalBi s i).r *
              (σ.a * D_op β (formalBi s i).a - D_op β σ.a * (formalBi s i).a)) -
            (1 / 8 : ℂ) • (hbar d * hbar d *
              (dtFormal σ.a * ((formalBi s i).a * (formalBi s i).a))))) := by
    rw [dissLagrangianFromL2, dissLagrangian, Finset.mul_sum, Finset.smul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.smul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [heq]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty => exact isDtTotalDeriv_zero
  | insert i fs hi ih =>
    rw [Finset.sum_insert hi]
    exact isDtTotalDeriv_add
      (dissLagrangian_term_mod_dt hβ σ (formalBi s i) hσ_r hσ_a (hbi_r i) (hbi_a i)) ih

private lemma raSmul_comm {d : ℕ} (a b : ℂ) (p : RAFieldPair (FormalField d)) :
    raSmul a (raSmul b p) = raSmul b (raSmul a p) := by
  refine RAFieldPair.ext ?_ ?_ <;> simp only [raSmul_r, raSmul_a, smul_smul, mul_comm]

private lemma raSmul_raSmul {d : ℕ} (a b : ℂ) (p : RAFieldPair (FormalField d)) :
    raSmul a (raSmul b p) = raSmul (a * b) p := by
  refine RAFieldPair.ext ?_ ?_ <;> simp only [raSmul_r, raSmul_a, smul_smul]

private lemma raSmul_one {d : ℕ} (p : RAFieldPair (FormalField d)) :
    raSmul 1 p = p := by
  refine RAFieldPair.ext ?_ ?_ <;> simp only [raSmul_r, raSmul_a, one_smul]

/-- KMS invariance of `dissLagrangian` modulo $\partial_t(\dots)$ (`eq (955–980)`) for arbitrary
spatial discrete-parity sign `εI` satisfying `εI ^ 2 = 1`. -/
theorem dissLagrangian_kms_of_sign {d : ℕ} (θ : KMSDiscreteOp d) {β : ℂ} (hβ : β ≠ 0)
    {εI : ℂ} (hεI : εI ^ 2 = 1)
    (σ σK : RAFieldPair (FormalField d)) (s sK : FormalSKFields d)
    (hσK : σK = kmsFormal θ β σ)
    (hiK : ∀ i : Fin d, formalBi sK i =
      ⟨εI • (kmsFormal θ β (formalBi s i)).r, εI • (kmsFormal θ β (formalBi s i)).a⟩)
    (hσ_r : IsAsymptoticallyStaticFormal σ.r) (hσ_a : IsAsymptoticallyStaticFormal σ.a)
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv (dissLagrangian β σK sK - θ.lift (dissLagrangian β σ s)) := by
  have hε2 : εI * εI = 1 := by linear_combination hεI
  have hσK_r : IsAsymptoticallyStaticFormal σK.r := by
    rw [hσK]; exact isAsymptoticallyStaticFormal_kmsFormalR θ β hσ_r hσ_a
  have hσK_a : IsAsymptoticallyStaticFormal σK.a := by
    rw [hσK]; exact isAsymptoticallyStaticFormal_kmsFormalA θ β hσ_r hσ_a
  have hbiK_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi sK i).r := fun i ↦ by
    rw [hiK i]
    exact isAsymptoticallyStaticFormal_smul εI
      (isAsymptoticallyStaticFormal_kmsFormalR θ β (hbi_r i) (hbi_a i))
  have hbiK_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi sK i).a := fun i ↦ by
    rw [hiK i]
    exact isAsymptoticallyStaticFormal_smul εI
      (isAsymptoticallyStaticFormal_kmsFormalA θ β (hbi_r i) (hbi_a i))
  have h1 : IsDtTotalDeriv (dissLagrangianFromL2 β σK sK - dissLagrangian β σK sK) :=
    dissLagrangianFromL2_eq_dissLagrangian_mod_dt hβ σK sK hσK_r hσK_a hbiK_r hbiK_a
  have h2 : IsDtTotalDeriv (θ.lift (dissLagrangianFromL2 β σ s - dissLagrangian β σ s)) :=
    θ.lift_isDtTotalDeriv
      (dissLagrangianFromL2_eq_dissLagrangian_mod_dt hβ σ s hσ_r hσ_a hbi_r hbi_a)
  have h3 : IsDtTotalDeriv
      (dissLagrangianFromL2 β σK sK - θ.lift (dissLagrangianFromL2 β σ s)) := by
    rw [dissLagrangianFromL2, dissLagrangianFromL2, hσK]
    have hiK' : ∀ i : Fin d, formalBi sK i = raSmul εI (kmsFormal θ β (formalBi s i)) :=
      fun i ↦ hiK i
    simp_rw [hiK']
    rw [_root_.map_sum, ← Finset.sum_sub_distrib]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction with
    | empty => exact isDtTotalDeriv_zero
    | insert i fs hi ih =>
      rw [Finset.sum_insert hi]
      refine isDtTotalDeriv_add ?_ ih
      have hbi_st : IsAsymptoticallyStaticFormal (formalBi s i).r ∧
          IsAsymptoticallyStaticFormal (formalBi s i).a := ⟨hbi_r i, hbi_a i⟩
      have hm1 := isAsymptoticallyStaticFormal_raMul hσ_r hσ_a hbi_st.1 hbi_st.2
      have hs1 := isAsymptoticallyStaticFormal_raSmul (1 / β) hm1.1 hm1.2
      have hDbi : IsAsymptoticallyStaticFormal (raMap (D_op β) (formalBi s i)).r ∧
          IsAsymptoticallyStaticFormal (raMap (D_op β) (formalBi s i)).a :=
        ⟨isAsymptoticallyStaticFormal_D_op β hbi_st.1,
          isAsymptoticallyStaticFormal_D_op β hbi_st.2⟩
      have hDσ : IsAsymptoticallyStaticFormal (raMap (D_op β) σ).r ∧
          IsAsymptoticallyStaticFormal (raMap (D_op β) σ).a :=
        ⟨isAsymptoticallyStaticFormal_D_op β hσ_r,
          isAsymptoticallyStaticFormal_D_op β hσ_a⟩
      have hs2 := isAsymptoticallyStaticFormal_raSmul (-1 / (2 * β)) hDσ.1 hDσ.2
      have hm2 := isAsymptoticallyStaticFormal_raMul hbi_st.1 hbi_st.2 hbi_st.1 hbi_st.2
      have hterm1 :
          IsDtTotalDeriv
            (L2_op β (raSmul (1 / β)
                  (raMul (kmsFormal θ β σ) (raSmul εI (kmsFormal θ β (formalBi s i)))))
                (raMap (D_op β) (raSmul εI (kmsFormal θ β (formalBi s i)))) -
              θ.lift (L2_op β (raSmul (1 / β) (raMul σ (formalBi s i)))
                (raMap (D_op β) (formalBi s i)))) := by
        have hmap_smul :
            raMap (D_op β) (raSmul εI (kmsFormal θ β (formalBi s i))) =
              raSmul εI (raMap (D_op β) (kmsFormal θ β (formalBi s i))) := by
          refine RAFieldPair.ext ?_ ?_ <;>
            simp only [raMap_r, raMap_a, raSmul_r, raSmul_a, map_smul]
        rw [raMul_comm (kmsFormal θ β σ), raMul_smul, raMul_comm _ (kmsFormal θ β σ),
          raSmul_comm (1 / β) εI, hmap_smul, L2_op_smul_left, L2_op_smul_right, smul_smul, hε2,
          one_smul, ← kmsFormal_raMul, ← kmsFormal_raSmul, ← kmsFormal_raMap_D_op]
        exact L2_kms_invariant θ β _ _ hs1.1 hs1.2 hDbi.1 hDbi.2
      have hterm2 :
          IsDtTotalDeriv
            (L2_op β (raSmul (-1 / (2 * β)) (raMap (D_op β) (kmsFormal θ β σ)))
                (raMul (raSmul εI (kmsFormal θ β (formalBi s i)))
                  (raSmul εI (kmsFormal θ β (formalBi s i)))) -
              θ.lift (L2_op β (raSmul (-1 / (2 * β)) (raMap (D_op β) σ))
                (raMul (formalBi s i) (formalBi s i)))) := by
        rw [raMul_smul, raMul_comm, raMul_smul, raSmul_raSmul, hε2, raSmul_one,
          ← kmsFormal_raMap_D_op, ← kmsFormal_raSmul, ← kmsFormal_raMul]
        exact L2_kms_invariant θ β _ _ hs2.1 hs2.2 hm2.1 hm2.2
      rw [_root_.map_add, show ∀ a b c d : FormalField d, (a + b) - (c + d) = (a - c) + (b - d) by
        intros; abel]
      exact isDtTotalDeriv_add hterm1 hterm2
  have heq :
      dissLagrangian β σK sK - θ.lift (dissLagrangian β σ s) =
        (dissLagrangianFromL2 β σK sK - θ.lift (dissLagrangianFromL2 β σ s)) -
          (dissLagrangianFromL2 β σK sK - dissLagrangian β σK sK) +
          θ.lift (dissLagrangianFromL2 β σ s - dissLagrangian β σ s) := by
    rw [_root_.map_sub]; abel
  rw [heq]
  exact isDtTotalDeriv_add (isDtTotalDeriv_sub h3 h1) h2

/-- KMS invariance of `dissLagrangian` modulo $\partial_t(\dots)$ (`eq (955–980)`). -/
theorem dissLagrangian_kms {d : ℕ} (θ : KMSDiscreteOp d) {β : ℂ} (hβ : β ≠ 0)
    (σ σK : RAFieldPair (FormalField d)) (s sK : FormalSKFields d)
    (hσK : σK = kmsFormal θ β σ)
    (hiK : ∀ i : Fin d, formalBi sK i = kmsFormal θ β (formalBi s i))
    (hσ_r : IsAsymptoticallyStaticFormal σ.r) (hσ_a : IsAsymptoticallyStaticFormal σ.a)
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv (dissLagrangian β σK sK - θ.lift (dissLagrangian β σ s)) :=
  dissLagrangian_kms_of_sign θ hβ (one_pow 2) σ σK s sK hσK
    (fun i ↦ RAFieldPair.ext (by simp [hiK i]) (by simp [hiK i])) hσ_r hσ_a hbi_r hbi_a

/-- Exact $U(1)$ gauge invariance of `dissLagrangian`. -/
theorem dissLagrangian_u1 {d : ℕ} (β : ℂ) (σ : RAFieldPair (FormalField d))
    (lam : RAFieldPair (FormalField d)) (s : FormalSKFields d) :
    dissLagrangian β σ (formalU1Transform lam s) = dissLagrangian β σ s := by
  simp only [dissLagrangian, formalBi_u1Transform]

/-- Diagonal shift invariance of `dissLagrangian` modulo $\partial_t(\dots)$ (`eq (990–996)`). -/
theorem dissLagrangian_diagShift {d : ℕ} {β : ℂ} (hβ : β ≠ 0)
    (σ : RAFieldPair (FormalField d)) {lam : FormalField d} (hlam : dtFormal lam = 0)
    (s : FormalSKFields d)
    (hσ_a : IsAsymptoticallyStaticFormal σ.a)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv
      (dissLagrangian β σ (formalDiagShiftTransform lam s) - dissLagrangian β σ s) := by
  have hr : ∀ i : Fin d,
      (formalBi (formalDiagShiftTransform lam s) i).r =
        (formalBi s i).r + diFormal i lam := fun i ↦ by
    simp only [formalBi_r, formalDiagShiftTransform_phi_r, formalDiagShiftTransform_gaugeX,
      map_add]
    abel
  have ha : ∀ i : Fin d,
      (formalBi (formalDiagShiftTransform lam s) i).a = (formalBi s i).a := fun i ↦ by
    simp only [formalBi_a, formalDiagShiftTransform_phi_a, formalDiagShiftTransform_gaugeX]
  have hvar :
      dissLagrangian β σ (formalDiagShiftTransform lam s) - dissLagrangian β σ s =
        (Complex.I / β) • ∑ i : Fin d,
          diFormal i lam * (σ.a * D_op β (formalBi s i).a - D_op β σ.a * (formalBi s i).a) := by
    rw [dissLagrangian, dissLagrangian]
    simp_rw [dtFormal_formalBi_diagShift hlam, hr, ha, add_mul, Finset.sum_add_distrib, smul_add,
      Finset.smul_sum]
    abel
  have hlam_i : ∀ i : Fin d, IsAsymptoticallyStaticFormal (diFormal i lam) := fun i ↦
    isAsymptoticallyStaticFormal_of_dtFormal_eq_zero
      (by rw [dtFormal_diFormal, hlam, map_zero])
  have hIβ : Complex.I / β = Complex.I * β⁻¹ := by field_simp [hβ]
  rw [hvar, hIβ]
  refine isDtTotalDeriv_smul (Complex.I * β⁻¹) ?_
  refine ⟨∑ i : Fin d, diFormal i lam * D2_op β (formalBi s i).a σ.a, ?_, ?_⟩
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dtFormal_mul, dtFormal_diFormal, hlam, map_zero, zero_mul, zero_add, dtFormal_D2_op,
      mul_comm (D_op β σ.a) (formalBi s i).a]
  · refine isTimeVanishingFormal_sum _ _ fun i _ ↦ ?_
    exact isAsymptoticallyStaticFormal_mul_isTimeVanishing (hlam_i i)
      (isTimeVanishingFormal_D2_op β (hbi_a i) hσ_a)

/-- Non-negativity of the imaginary part of `dissLagrangian` at leading order $\hbar^0$
(`eq (984–989)`) when $\beta > 0$ and $\sigma_0 \ge 0$. -/
theorem dissLagrangian_imag_nonneg_coeff_zero {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (σ : RAFieldPair (FormalField d)) (s : SKFields d)
    (hσ_re : ∀ p : Spacetime d, 0 ≤ (PowerSeries.coeff 0 σ.r p).re)
    (hσ_im : ∀ p : Spacetime d, (PowerSeries.coeff 0 σ.r p).im = 0)
    (_hσa_im : ∀ p : Spacetime d, (PowerSeries.coeff 0 σ.a p).im = 0)
    (hbir : ∀ i p, (dt (fieldBi s i).r p).im = 0)
    (_hbim : ∀ i p, ((fieldBi s i).r p).im = 0)
    (hbia : ∀ i p, ((fieldBi s i).a p).im = 0)
    (p : Spacetime d) :
    0 ≤ (PowerSeries.coeff 0 (dissLagrangian (β : ℂ) σ (liftSKFields s)) p).im := by
  have hc_dt_gen : ∀ f : FormalField d,
      PowerSeries.constantCoeff (dtFormal f) = dt (PowerSeries.constantCoeff f) := fun f ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_dtFormal,
      PowerSeries.coeff_zero_eq_constantCoeff]
  have hc_di_gen : ∀ (i : Fin d) (f : FormalField d),
      PowerSeries.constantCoeff (diFormal i f) = di i (PowerSeries.constantCoeff f) := fun i f ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_diFormal,
      PowerSeries.coeff_zero_eq_constantCoeff]
  have hc_D_gen : ∀ f : FormalField d,
      PowerSeries.constantCoeff (D_op (β : ℂ) f) = PowerSeries.constantCoeff f := fun f ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, D_op_coeff_zero,
      PowerSeries.coeff_zero_eq_constantCoeff]
  have hsum_apply : ∀ (s0 : Finset (Fin d)) (g : Fin d → SmoothField d) (q : Spacetime d),
      (∑ i ∈ s0, g i) q = ∑ i ∈ s0, g i q := by
    intro s0 g q
    induction s0 using Finset.induction with
    | empty => simp
    | @insert i s0 hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, SmoothField.add_apply, ih]
  rw [dissLagrangian, PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [liftSKFields_phi_r, liftSKFields_phi_a, liftSKFields_gaugeX_r,
    liftSKFields_gaugeX_a, formalBi_r, formalBi_a, hc_dt_gen, hc_di_gen, hc_D_gen,
    map_add, map_sub, map_mul, map_sum, PowerSeries.constantCoeff_smul, liftField_def,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hbar_def, zero_mul,
    smul_zero, sub_zero]
  simp only [SmoothField.add_apply, SmoothField.sub_apply, SmoothField.mul_apply,
    SmoothField.smul_apply, hsum_apply]
  have h2_0 : ∀ i : Fin d,
      (PowerSeries.constantCoeff σ.a p * (di i s.phi.a p + (s.gaugeX i).a p) -
        PowerSeries.constantCoeff σ.a p * (di i s.phi.a p + (s.gaugeX i).a p)) = 0 :=
    fun _ ↦ sub_self _
  rw [show (∑ i : Fin d, (di i s.phi.r p + (s.gaugeX i).r p) *
      (PowerSeries.constantCoeff σ.a p * (di i s.phi.a p + (s.gaugeX i).a p) -
        PowerSeries.constantCoeff σ.a p * (di i s.phi.a p + (s.gaugeX i).a p))) = 0 by
    simp only [h2_0, mul_zero, Finset.sum_const_zero]]
  simp only [mul_zero, add_zero]
  have hre_sig : (PowerSeries.constantCoeff σ.r p).im = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hσ_im p
  have h_re_nonneg : 0 ≤ (PowerSeries.constantCoeff σ.r p).re := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hσ_re p
  have him_prod :
      ((PowerSeries.constantCoeff σ.r p) *
          ∑ i : Fin d, (di i s.phi.a p + (s.gaugeX i).a p) *
            ((Complex.I / (β : ℂ)) * (di i s.phi.a p + (s.gaugeX i).a p) -
              (dt (di i s.phi.r) p + dt (s.gaugeX i).r p))).im =
        (PowerSeries.constantCoeff σ.r p).re *
          ((1 / β) * ∑ i : Fin d, ((fieldBi s i).a p).re ^ 2) := by
    rw [Complex.mul_im, hre_sig, zero_mul, add_zero, Complex.im_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha := hbia i p
    have hr := hbir i p
    simp only [fieldBi_a, fieldBi_r, SmoothField.add_apply, map_add] at ha hr
    rw [Complex.mul_im, Complex.sub_im, Complex.mul_im,
      Complex.div_ofReal_im, Complex.I_im, Complex.div_ofReal_re, Complex.I_re,
      Complex.sub_re, Complex.mul_re, hr, ha]
    simp [fieldBi_a, SmoothField.add_apply, sq]; ring
  rw [him_prod]
  exact mul_nonneg h_re_nonneg (mul_nonneg (one_div_nonneg.mpr hβ.le)
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))

/-! ### Complete quantum Lagrangian KMS invariance (`eq (1000–1012)`) -/

private lemma polyToRA_smul_pair {d : ℕ} (ε : ℂ) (p : Polynomial ℂ)
    (f : RAFieldPair (FormalField d)) :
    polyToRA p ⟨ε • f.r, ε • f.a⟩ = polyToRA (p.comp (Polynomial.C ε * Polynomial.X)) f := by
  have haeval : ∀ u : FormalField d,
      Polynomial.aeval (ε • u) p =
        Polynomial.aeval u (p.comp (Polynomial.C ε * Polynomial.X)) := fun u ↦ by
    rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      ← Algebra.smul_def]
  have hshift : ∀ (s : ℂ), ε • f.r + s • (hbar d * (ε • f.a)) =
      ε • (f.r + s • (hbar d * f.a)) := fun s ↦ by
    rw [mul_smul_comm, smul_comm s ε, smul_add]
  have hshift_sub : ∀ (s : ℂ), ε • f.r - s • (hbar d * (ε • f.a)) =
      ε • (f.r - s • (hbar d * f.a)) := fun s ↦ by
    rw [mul_smul_comm, smul_comm s ε, smul_sub]
  refine RAFieldPair.ext ?_ ?_
  · rw [polyToRA_r_eq_half_sum, polyToRA_r_eq_half_sum]
    dsimp only
    rw [hshift, hshift_sub, haeval, haeval]
  · refine hbar_mul_injective ?_
    rw [hbar_mul_polyToRA_a, hbar_mul_polyToRA_a]
    dsimp only
    rw [hshift, hshift_sub, haeval, haeval]

/-- Exact KMS invariance modulo $\partial_t(\dots)$ for `polyQuantumLagrangian` (`eq (1000–1012)`)
for arbitrary discrete parity signs `εT, εI` (`εI ^ 2 = 1`) preserving `p` and `σ`. -/
theorem polyQuantumLagrangian_kms_of_sign {d : ℕ} (θ : KMSDiscreteOp d) {β : ℂ} (hβ : β ≠ 0)
    {εT εI : ℂ} (hεI : εI ^ 2 = 1) (p σ : Polynomial ℂ)
    (hp_sym : p.comp (Polynomial.C εT * Polynomial.X) = p)
    (hσ_sym : σ.comp (Polynomial.C εT * Polynomial.X) = σ)
    (s sK : FormalSKFields d)
    (htK : formalBt sK =
      ⟨εT • (kmsFormal θ β (formalBt s)).r, εT • (kmsFormal θ β (formalBt s)).a⟩)
    (hiK : ∀ i : Fin d, formalBi sK i =
      ⟨εI • (kmsFormal θ β (formalBi s i)).r, εI • (kmsFormal θ β (formalBi s i)).a⟩)
    (hbt_r : IsAsymptoticallyStaticFormal (formalBt s).r)
    (hbt_a : IsAsymptoticallyStaticFormal (formalBt s).a)
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv
      (polyQuantumLagrangian β p σ sK - θ.lift (polyQuantumLagrangian β p σ s)) := by
  rw [polyQuantumLagrangian, polyQuantumLagrangian, htK, polyToRA_smul_pair, hp_sym,
    polyToRA_smul_pair, hσ_sym, polyToRA_kms, polyToRA_kms]
  have hp_st := isAsymptoticallyStaticFormal_polyToRA p hbt_r hbt_a
  have hσ_st := isAsymptoticallyStaticFormal_polyToRA σ hbt_r hbt_a
  have hL1 : IsDtTotalDeriv
      ((kmsFormal θ β (polyToRA p (formalBt s))).a - θ.lift (polyToRA p (formalBt s)).a) :=
    L1_kms_invariant θ β (polyToRA p (formalBt s)) hp_st.1 hp_st.2
  have hDiss : IsDtTotalDeriv
      (dissLagrangian β (kmsFormal θ β (polyToRA σ (formalBt s))) sK -
        θ.lift (dissLagrangian β (polyToRA σ (formalBt s)) s)) :=
    dissLagrangian_kms_of_sign θ hβ hεI (polyToRA σ (formalBt s)) _ s sK rfl hiK
      hσ_st.1 hσ_st.2 hbi_r hbi_a
  rw [_root_.map_add, show ∀ a b c d : FormalField d, (a + b) - (c + d) = (a - c) + (b - d) by
    intros; abel]
  exact isDtTotalDeriv_add hL1 hDiss

/-- Exact KMS invariance modulo $\partial_t(\dots)$ for `polyQuantumLagrangian`
(`eq (1000–1012)`). -/
theorem polyQuantumLagrangian_kms {d : ℕ} (θ : KMSDiscreteOp d) {β : ℂ} (hβ : β ≠ 0)
    (p σ : Polynomial ℂ) (s sK : FormalSKFields d)
    (htK : formalBt sK = kmsFormal θ β (formalBt s))
    (hiK : ∀ i : Fin d, formalBi sK i = kmsFormal θ β (formalBi s i))
    (hbt_r : IsAsymptoticallyStaticFormal (formalBt s).r)
    (hbt_a : IsAsymptoticallyStaticFormal (formalBt s).a)
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv
      (polyQuantumLagrangian β p σ sK - θ.lift (polyQuantumLagrangian β p σ s)) :=
  polyQuantumLagrangian_kms_of_sign θ hβ (εT := 1) (one_pow 2) p σ
    (by simp only [map_one, one_mul, Polynomial.comp_X])
    (by simp only [map_one, one_mul, Polynomial.comp_X]) s sK
    (RAFieldPair.ext (by simp [htK]) (by simp [htK]))
    (fun i ↦ RAFieldPair.ext (by simp [hiK i]) (by simp [hiK i])) hbt_r hbt_a hbi_r hbi_a

/-- KMS invariance of `polyQuantumLagrangian` under all four discrete symmetries
`par ∈ {T, PT, CT, CPT}` (`tab:CPT`, `eq (581, 604, 1000–1012)`). -/
theorem polyQuantumLagrangian_kms_parity {d : ℕ} (par : DiscreteParity) {β : ℂ} (hβ : β ≠ 0)
    (p σ : Polynomial ℂ)
    (hp_sym : par = .T ∨ par = .PT ∨ p.comp (-Polynomial.X) = p)
    (hσ_sym : par = .T ∨ par = .PT ∨ σ.comp (-Polynomial.X) = σ)
    (s : FormalSKFields d)
    (hbt_r : IsAsymptoticallyStaticFormal (formalBt s).r)
    (hbt_a : IsAsymptoticallyStaticFormal (formalBt s).a)
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv
      (polyQuantumLagrangian β p σ (formalKMSSK par β s) -
        (timeReverseKMS d ((paritySigns par).2.1 : ℝ) (by cases par <;> simp)).lift
          (polyQuantumLagrangian β p σ s)) := by
  let θ := timeReverseKMS d ((paritySigns par).2.1 : ℝ) (by cases par <;> simp)
  have hεI : (((paritySigns par).2.1 * (paritySigns par).2.2.1) : ℂ) ^ 2 = 1 := by
    cases par <;> simp
  have hp' : p.comp (Polynomial.C ((paritySigns par).2.2.2 : ℂ) * Polynomial.X) = p := by
    rcases hp_sym with rfl | rfl | hp
    · simp
    · simp
    · cases par <;> simp [hp]
  have hσ' : σ.comp (Polynomial.C ((paritySigns par).2.2.2 : ℂ) * Polynomial.X) = σ := by
    rcases hσ_sym with rfl | rfl | hσ
    · simp
    · simp
    · cases par <;> simp [hσ]
  exact polyQuantumLagrangian_kms_of_sign θ hβ hεI p σ hp' hσ' s (formalKMSSK par β s)
    (formalBt_formalKMSSK par β s) (formalBi_formalKMSSK par β s) hbt_r hbt_a hbi_r hbi_a

/-- Joint non-vacuity witness for `polyQuantumLagrangian_kms_parity` across all four discrete
symmetries `T`, `PT`, `CT`, and `CPT` on a non-zero time-vanishing non-linear SK configuration. -/
theorem polyQuantumLagrangian_kms_nonvacuous (par : DiscreteParity) :
    ∃ (β : ℂ) (p σ : Polynomial ℂ) (s : FormalSKFields 1),
      β ≠ 0 ∧ (par = .T ∨ par = .PT ∨ p.comp (-Polynomial.X) = p) ∧
      (par = .T ∨ par = .PT ∨ σ.comp (-Polynomial.X) = σ) ∧
      IsAsymptoticallyStaticFormal (formalBt s).r ∧
      IsAsymptoticallyStaticFormal (formalBt s).a ∧
      (∀ i : Fin 1, IsAsymptoticallyStaticFormal (formalBi s i).r) ∧
      (∀ i : Fin 1, IsAsymptoticallyStaticFormal (formalBi s i).a) ∧
      polyQuantumLagrangian β p σ s ≠ 0 ∧
      IsDtTotalDeriv
        (polyQuantumLagrangian β p σ (formalKMSSK par β s) -
          (timeReverseKMS 1 ((paritySigns par).2.1 : ℝ) (by cases par <;> simp)).lift
            (polyQuantumLagrangian β p σ s)) := by
  let g : FormalField 1 := liftField (gaussianTime 1)
  let s : FormalSKFields 1 := ⟨⟨0, 0⟩, ⟨g, g⟩, fun _ ↦ ⟨0, g⟩⟩
  let p : Polynomial ℂ := Polynomial.X ^ 2
  let σ : Polynomial ℂ := Polynomial.C 1 + Polynomial.X ^ 2
  have hp_even : p.comp (-Polynomial.X) = p := by simp [p]
  have hσ_even : σ.comp (-Polynomial.X) = σ := by simp [σ]
  have hg_st : IsAsymptoticallyStaticFormal g :=
    isAsymptoticallyStaticFormal_of_isTimeVanishing
      (isTimeVanishingFormal_liftField gaussianTime_isTimeVanishing)
  have hbtr : IsAsymptoticallyStaticFormal (formalBt s).r := by simpa [formalBt_r, s] using hg_st
  have hbta : IsAsymptoticallyStaticFormal (formalBt s).a := by simpa [formalBt_a, s] using hg_st
  have hbir : ∀ i : Fin 1, IsAsymptoticallyStaticFormal (formalBi s i).r := fun _ ↦ by
    simpa [formalBi_r, s] using isAsymptoticallyStaticFormal_zero
  have hbia : ∀ i : Fin 1, IsAsymptoticallyStaticFormal (formalBi s i).a := fun _ ↦ by
    simpa [formalBi_a, s] using hg_st
  have hne : polyQuantumLagrangian 1 p σ s ≠ 0 := by
    intro h0
    have hc := congrArg (fun u : FormalField 1 ↦ (PowerSeries.coeff 0 u 0).im) h0
    have hhbar0 : PowerSeries.constantCoeff (hbar 1) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_hbar_zero]
    have hp0 : (PowerSeries.coeff 0 (polyToRA p (formalBt s)).a 0).im = 0 := by
      have hm := polyToRA_mul Polynomial.X Polynomial.X (formalBt s)
      rw [show Polynomial.X * Polynomial.X = p from (sq _).symm] at hm
      rw [hm, raMul_a, polyToRA_X, show (formalBt s).r = g by simp [s, formalBt_r],
        show (formalBt s).a = g by simp [s, formalBt_a], PowerSeries.coeff_zero_eq_constantCoeff,
        map_add, map_mul, SmoothField.add_apply, SmoothField.mul_apply]
      simp [g, liftField_def]
    have hD0 : PowerSeries.constantCoeff (D_op 1 g) = gaussianTime 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, D_op_coeff_zero,
        PowerSeries.coeff_zero_eq_constantCoeff]
      simp [g, liftField_def]
    have hσ0 : PowerSeries.constantCoeff (polyToRA σ (formalBt s)).r =
        1 + gaussianTime 1 * gaussianTime 1 := by
      have hm := polyToRA_mul Polynomial.X Polynomial.X (formalBt s)
      rw [show Polynomial.X * Polynomial.X = Polynomial.X ^ 2 from (sq _).symm] at hm
      dsimp only [σ]
      rw [polyToRA_add, polyToRA_C, hm, raAdd_r, raMul_r, polyToRA_X,
        show (formalBt s).r = g by simp [s, formalBt_r],
        show (formalBt s).a = g by simp [s, formalBt_a]]
      simp only [map_add, PowerSeries.constantCoeff_smul, map_mul, hhbar0, zero_mul, smul_zero,
        add_zero]
      simp [g, liftField_def]
    rw [polyQuantumLagrangian, dissLagrangian, map_add, SmoothField.add_apply, Complex.add_im,
      hp0, zero_add] at hc
    simp only [s, formalBi_r, formalBi_a, map_zero, zero_add, add_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, smul_zero, sub_zero, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, div_one, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_smul, map_sub, map_mul, hσ0, hD0, hhbar0] at hc
    simp [g, liftField_def] at hc
  exact ⟨1, p, σ, s, one_ne_zero, Or.inr (Or.inr hp_even), Or.inr (Or.inr hσ_even),
    hbtr, hbta, hbir, hbia, hne, polyQuantumLagrangian_kms_parity par one_ne_zero p σ
      (Or.inr (Or.inr hp_even)) (Or.inr (Or.inr hσ_even)) s hbtr hbta hbir hbia⟩

/-- Exact KMS invariance modulo $\partial_t(\dots)$ for `quantumLagrangian` given covariant
non-linear jets `pJet`, `sJet` and spatial parity sign `εI` (`εI ^ 2 = 1`). -/
theorem quantumLagrangian_kms_of_sign {d : ℕ} (θ : KMSDiscreteOp d) {β : ℂ} (hβ : β ≠ 0)
    {εI : ℂ} (hεI : εI ^ 2 = 1)
    (pJet sJet pJetK sJetK : FormalJet d) (s sK : FormalSKFields d)
    (hpK : jetToRA (formalBt sK).a pJetK = kmsFormal θ β (jetToRA (formalBt s).a pJet))
    (hsK : jetToRA (formalBt sK).a sJetK = kmsFormal θ β (jetToRA (formalBt s).a sJet))
    (hiK : ∀ i : Fin d, formalBi sK i =
      ⟨εI • (kmsFormal θ β (formalBi s i)).r, εI • (kmsFormal θ β (formalBi s i)).a⟩)
    (hp_r : IsAsymptoticallyStaticFormal (jetToRA (formalBt s).a pJet).r)
    (hp_a : IsAsymptoticallyStaticFormal (jetToRA (formalBt s).a pJet).a)
    (hs_r : IsAsymptoticallyStaticFormal (jetToRA (formalBt s).a sJet).r)
    (hs_a : IsAsymptoticallyStaticFormal (jetToRA (formalBt s).a sJet).a)
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv
      (quantumLagrangian β pJetK sJetK sK - θ.lift (quantumLagrangian β pJet sJet s)) := by
  rw [quantumLagrangian, quantumLagrangian, hpK, hsK]
  have hL1 : IsDtTotalDeriv
      ((kmsFormal θ β (jetToRA (formalBt s).a pJet)).a -
        θ.lift (jetToRA (formalBt s).a pJet).a) :=
    L1_kms_invariant θ β (jetToRA (formalBt s).a pJet) hp_r hp_a
  have hDiss : IsDtTotalDeriv
      (dissLagrangian β (kmsFormal θ β (jetToRA (formalBt s).a sJet)) sK -
        θ.lift (dissLagrangian β (jetToRA (formalBt s).a sJet) s)) :=
    dissLagrangian_kms_of_sign θ hβ hεI (jetToRA (formalBt s).a sJet) _ s sK rfl hiK
      hs_r hs_a hbi_r hbi_a
  rw [_root_.map_add, show ∀ a b c d : FormalField d, (a + b) - (c + d) = (a - c) + (b - d) by
    intros; abel]
  exact isDtTotalDeriv_add hL1 hDiss

/-- Exact KMS invariance modulo $\partial_t(\dots)$ for `quantumLagrangian` given covariant
non-linear jets `pJet`, `sJet`. -/
theorem quantumLagrangian_kms {d : ℕ} (θ : KMSDiscreteOp d) {β : ℂ} (hβ : β ≠ 0)
    (pJet sJet pJetK sJetK : FormalJet d) (s sK : FormalSKFields d)
    (hpK : jetToRA (formalBt sK).a pJetK = kmsFormal θ β (jetToRA (formalBt s).a pJet))
    (hsK : jetToRA (formalBt sK).a sJetK = kmsFormal θ β (jetToRA (formalBt s).a sJet))
    (hiK : ∀ i : Fin d, formalBi sK i = kmsFormal θ β (formalBi s i))
    (hp_r : IsAsymptoticallyStaticFormal (jetToRA (formalBt s).a pJet).r)
    (hp_a : IsAsymptoticallyStaticFormal (jetToRA (formalBt s).a pJet).a)
    (hs_r : IsAsymptoticallyStaticFormal (jetToRA (formalBt s).a sJet).r)
    (hs_a : IsAsymptoticallyStaticFormal (jetToRA (formalBt s).a sJet).a)
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv
      (quantumLagrangian β pJetK sJetK sK - θ.lift (quantumLagrangian β pJet sJet s)) :=
  quantumLagrangian_kms_of_sign θ hβ (one_pow 2) pJet sJet pJetK sJetK s sK hpK hsK
    (fun i ↦ RAFieldPair.ext (by simp [hiK i]) (by simp [hiK i])) hp_r hp_a hs_r hs_a hbi_r hbi_a

/-- KMS invariance of `quantumLagrangian` derived from asymptotic staticity of `(formalBt s).a`,
the jet derivatives `pJet`, `sJet`, and the spatial invariants `formalBi s i`. -/
theorem quantumLagrangian_kms_of_jet {d : ℕ} (θ : KMSDiscreteOp d) {β : ℂ} (hβ : β ≠ 0)
    (pJet sJet pJetK sJetK : FormalJet d) (s sK : FormalSKFields d)
    (hpK : jetToRA (formalBt sK).a pJetK = kmsFormal θ β (jetToRA (formalBt s).a pJet))
    (hsK : jetToRA (formalBt sK).a sJetK = kmsFormal θ β (jetToRA (formalBt s).a sJet))
    (hiK : ∀ i : Fin d, formalBi sK i = kmsFormal θ β (formalBi s i))
    (hbt_a : IsAsymptoticallyStaticFormal (formalBt s).a)
    (hpJet : ∀ k : ℕ, IsAsymptoticallyStaticFormal (pJet k))
    (hsJet : ∀ k : ℕ, IsAsymptoticallyStaticFormal (sJet k))
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv
      (quantumLagrangian β pJetK sJetK sK - θ.lift (quantumLagrangian β pJet sJet s)) :=
  quantumLagrangian_kms θ hβ pJet sJet pJetK sJetK s sK hpK hsK hiK
    (isAsymptoticallyStaticFormal_jetToRA_r hbt_a fun k ↦ hpJet (2 * k))
    (isAsymptoticallyStaticFormal_jetToRA_a hbt_a fun k ↦ hpJet (2 * k + 1))
    (isAsymptoticallyStaticFormal_jetToRA_r hbt_a fun k ↦ hsJet (2 * k))
    (isAsymptoticallyStaticFormal_jetToRA_a hbt_a fun k ↦ hsJet (2 * k + 1))
    hbi_r hbi_a

/-! ### $\mathcal{O}(\hbar^4, B_a^5)$ Taylor expansions (`eq (1016–1065)`) -/

private lemma D_op_hbar_pow {d : ℕ} (β : ℂ) (k : ℕ) (f : FormalField d) :
    D_op β (hbar d ^ k * f) = hbar d ^ k * D_op β f := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, D_op_def, evalDtSeries_hbar_mul_comm, ← D_op_def, ih,
      ← mul_assoc]

private lemma dtFormal_hbar_pow {d : ℕ} (k : ℕ) (f : FormalField d) :
    dtFormal (hbar d ^ k * f) = hbar d ^ k * dtFormal f := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, dtFormal_hbar_mul, ih, ← mul_assoc]

private lemma quantumLagrangian_sub_expand4_eq {d : ℕ} {β : ℂ} (hβ : β ≠ 0)
    (pJet sJet : FormalJet d) (s : FormalSKFields d) :
    let bat := (formalBt s).a
    let bi (i : Fin d) := formalBi s i
    let rA := jetTail4A bat pJet
    let rR := jetTail4R bat sJet
    let rSA := jetTail4A bat sJet
    quantumLagrangian β pJet sJet s - quantumLagrangianExpand4 β pJet sJet s =
      hbar d ^ 4 *
        (bat ^ 5 * rA +
          bat ^ 4 * rR * ∑ i : Fin d, (bi i).a *
            ((Complex.I / β) • D_op β (bi i).a - dtFormal (bi i).r) +
          (Complex.I / β) • ∑ i : Fin d, (bi i).r *
            (bat ^ 5 * rSA * D_op β (bi i).a - D_op β (bat ^ 5 * rSA) * (bi i).a) -
          (1 / 8 : ℂ) • (dtFormal ((1 / 24 : ℂ) • (bat ^ 3 * sJet 3) +
              hbar d ^ 2 * bat ^ 5 * rSA) * ∑ i : Fin d, (bi i).a * (bi i).a)) := by
  let bat := (formalBt s).a
  let bi (i : Fin d) := formalBi s i
  let rA := jetTail4A bat pJet
  let rR := jetTail4R bat sJet
  let rSA := jetTail4A bat sJet
  have hpJet :
      (jetToRA bat pJet).a -
          (bat * pJet 1 + (1 / 24 : ℂ) • (hbar d ^ 2 * bat ^ 3 * pJet 3)) =
        hbar d ^ 4 * (bat ^ 5 * rA) := by
    rw [jetToRA_a_trunc4]; dsimp only [bat, rA]; ring
  have hc8 : (Complex.I / (8 * β) : ℂ) = (Complex.I / β) * (1 / 8 : ℂ) := by
    field_simp [hβ]
  have hc24 : (Complex.I / (24 * β) : ℂ) = (Complex.I / β) * (1 / 24 : ℂ) := by
    field_simp [hβ]
  have hDiss :
      dissLagrangian β (jetToRA bat sJet) s -
          (-sJet 0 * ∑ i : Fin d, (bi i).a * dtFormal (bi i).r +
            (Complex.I / β) • (sJet 0 * ∑ i : Fin d, (bi i).a * D_op β (bi i).a) +
            (Complex.I / β) • ∑ i : Fin d, (bi i).r *
              (bat * sJet 1 * D_op β (bi i).a - (bi i).a * D_op β (bat * sJet 1)) -
            (1 / 8 : ℂ) • (hbar d ^ 2 * sJet 2 * bat ^ 2 *
              ∑ i : Fin d, (bi i).a * dtFormal (bi i).r) -
            (1 / 8 : ℂ) • (hbar d ^ 2 * dtFormal (sJet 1 * bat) *
              ∑ i : Fin d, (bi i).a * (bi i).a) +
            (Complex.I / (8 * β)) • (hbar d ^ 2 * sJet 2 * bat ^ 2 *
              ∑ i : Fin d, (bi i).a * D_op β (bi i).a) +
            (Complex.I / (24 * β)) • (hbar d ^ 2 * ∑ i : Fin d, (bi i).r *
              (bat ^ 3 * sJet 3 * D_op β (bi i).a - (bi i).a * D_op β (bat ^ 3 * sJet 3)))) =
        hbar d ^ 4 *
          (bat ^ 4 * rR * ∑ i : Fin d, (bi i).a *
            ((Complex.I / β) • D_op β (bi i).a - dtFormal (bi i).r) +
          (Complex.I / β) • ∑ i : Fin d, (bi i).r *
            (bat ^ 5 * rSA * D_op β (bi i).a - D_op β (bat ^ 5 * rSA) * (bi i).a) -
          (1 / 8 : ℂ) • (dtFormal ((1 / 24 : ℂ) • (bat ^ 3 * sJet 3) +
              hbar d ^ 2 * bat ^ 5 * rSA) * ∑ i : Fin d, (bi i).a * (bi i).a)) := by
    rw [dissLagrangian, jetToRA_r_trunc4, jetToRA_a_trunc4]
    dsimp only [bat, bi, rR, rSA]
    rw [show sJet 1 * (formalBt s).a = (formalBt s).a * sJet 1 by ring,
      show hbar d * hbar d = hbar d ^ 2 by rw [sq], hc8, hc24]
    simp only [map_add, map_smul, mul_assoc, D_op_hbar_pow, dtFormal_hbar_pow]
    simp only [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Algebra.smul_def, map_mul]
    ring
  have hsplit_lhs :
      quantumLagrangian β pJet sJet s - quantumLagrangianExpand4 β pJet sJet s =
        ((jetToRA bat pJet).a -
            (bat * pJet 1 + (1 / 24 : ℂ) • (hbar d ^ 2 * bat ^ 3 * pJet 3))) +
          (dissLagrangian β (jetToRA bat sJet) s -
            (-sJet 0 * ∑ i : Fin d, (bi i).a * dtFormal (bi i).r +
              (Complex.I / β) • (sJet 0 * ∑ i : Fin d, (bi i).a * D_op β (bi i).a) +
              (Complex.I / β) • ∑ i : Fin d, (bi i).r *
                (bat * sJet 1 * D_op β (bi i).a - (bi i).a * D_op β (bat * sJet 1)) -
              (1 / 8 : ℂ) • (hbar d ^ 2 * sJet 2 * bat ^ 2 *
                ∑ i : Fin d, (bi i).a * dtFormal (bi i).r) -
              (1 / 8 : ℂ) • (hbar d ^ 2 * dtFormal (sJet 1 * bat) *
                ∑ i : Fin d, (bi i).a * (bi i).a) +
              (Complex.I / (8 * β)) • (hbar d ^ 2 * sJet 2 * bat ^ 2 *
                ∑ i : Fin d, (bi i).a * D_op β (bi i).a) +
              (Complex.I / (24 * β)) • (hbar d ^ 2 * ∑ i : Fin d, (bi i).r *
                (bat ^ 3 * sJet 3 * D_op β (bi i).a -
                  (bi i).a * D_op β (bat ^ 3 * sJet 3))))) := by
    rw [quantumLagrangian, quantumLagrangianExpand4]
    dsimp only [bat, bi]
    rw [neg_mul]
    abel
  rw [hsplit_lhs, hpJet, hDiss]
  ring

/-- Exact $\mathcal{O}(\hbar^4, B_a^5)$ remainder formula (`eq (1016–1040)`):
`quantumLagrangian - quantumLagrangianExpand4` is strictly divisible by `hbar d ^ 4` and has
degree $\ge 5$ in the noise fields `(B_{at}, B_{ai})`. -/
theorem quantumLagrangian_expand_ba4 {d : ℕ} {β : ℂ} (hβ : β ≠ 0) (pJet sJet : FormalJet d)
    (s : FormalSKFields d) :
    ∃ rem : FormalField d,
      quantumLagrangian β pJet sJet s - quantumLagrangianExpand4 β pJet sJet s =
        hbar d ^ 4 * rem :=
  ⟨_, quantumLagrangian_sub_expand4_eq hβ pJet sJet s⟩

/-- Exact coefficient equality `PowerSeries.coeff n` for `n < 4` between `quantumLagrangian`
and `quantumLagrangianExpand4` (`eq (1016–1040)`). -/
theorem coeff_lt_four_quantumLagrangian_eq_expand4 {d : ℕ} {β : ℂ} (hβ : β ≠ 0)
    (pJet sJet : FormalJet d) (s : FormalSKFields d) {n : ℕ} (hn : n < 4) :
    PowerSeries.coeff n (quantumLagrangian β pJet sJet s) =
      PowerSeries.coeff n (quantumLagrangianExpand4 β pJet sJet s) := by
  obtain ⟨rem, hrem⟩ := quantumLagrangian_expand_ba4 hβ pJet sJet s
  have hc0 : PowerSeries.coeff n (hbar d ^ 4 * rem) = 0 := by
    rw [coeff_hbar_pow_mul]
    simp only [eq_false (by omega : ¬ 4 ≤ n), ite_false]
  have hsub := congrArg (PowerSeries.coeff n) hrem
  rw [map_sub, hc0, sub_eq_zero] at hsub
  exact hsub

private lemma coeff_jetTail4R {d : ℕ} (fa : FormalField d) (F : FormalJet d) (n : ℕ) :
    PowerSeries.coeff n (jetTail4R fa F) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (1 / ((2 * (j + 2))! : ℂ) * (1 / 2 : ℂ) ^ (2 * (j + 2))) •
          PowerSeries.coeff (n - 2 * j) (fa ^ (2 * j) * F (2 * j + 4)) :=
  PowerSeries.coeff_mk _ _

private lemma coeff_jetTail4A {d : ℕ} (fa : FormalField d) (F : FormalJet d) (n : ℕ) :
    PowerSeries.coeff n (jetTail4A fa F) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (1 / ((2 * (j + 2) + 1)! : ℂ) * (1 / 2 : ℂ) ^ (2 * (j + 2))) •
          PowerSeries.coeff (n - 2 * j) (fa ^ (2 * j) * F (2 * j + 5)) :=
  PowerSeries.coeff_mk _ _

/-- Full all-orders equality between `quantumLagrangian` and `quantumLagrangianExpand4` when
`pJet` vanishes from order `5` and `sJet` vanishes from order `3`. -/
theorem quantumLagrangian_eq_expand4 {d : ℕ} {β : ℂ} (hβ : β ≠ 0)
    {pJet sJet : FormalJet d}
    (hpJet : ∀ k : ℕ, 5 ≤ k → pJet k = 0)
    (hsJet : ∀ k : ℕ, 3 ≤ k → sJet k = 0)
    (s : FormalSKFields d) :
    quantumLagrangian β pJet sJet s = quantumLagrangianExpand4 β pJet sJet s := by
  have hA : jetTail4A (formalBt s).a pJet = 0 := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_jetTail4A, map_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hpJet (2 * j + 5) (by omega), mul_zero,
      map_zero, smul_zero]
  have hR : jetTail4R (formalBt s).a sJet = 0 := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_jetTail4R, map_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hsJet (2 * j + 4) (by omega), mul_zero,
      map_zero, smul_zero]
  have hSA : jetTail4A (formalBt s).a sJet = 0 := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_jetTail4A, map_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hsJet (2 * j + 5) (by omega), mul_zero,
      map_zero, smul_zero]
  have hs3 : sJet 3 = 0 := hsJet 3 le_rfl
  have hsub := quantumLagrangian_sub_expand4_eq hβ pJet sJet s
  dsimp only at hsub
  rw [hA, hR, hSA, hs3] at hsub
  simp only [mul_zero, zero_mul, smul_zero, map_zero, add_zero, sub_zero,
    Finset.sum_const_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- Equivalence modulo $\partial_t(\dots)$ between `quantumLagrangianExpand4` (`eq (1016–1040)`)
and `quantumLagrangianMuD2Expand4` (`eq (1042–1065)`). -/
theorem quantumLagrangianExpand4_eq_mu_D2_mod_dt {d : ℕ} {β : ℂ} (hβ : β ≠ 0)
    (pJet sJet : FormalJet d) (s : FormalSKFields d)
    (hbt_a : IsAsymptoticallyStaticFormal (formalBt s).a)
    (hsJet1 : IsAsymptoticallyStaticFormal (sJet 1))
    (hsJet3 : IsAsymptoticallyStaticFormal (sJet 3))
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv
      (quantumLagrangianExpand4 β pJet sJet s -
        quantumLagrangianMuD2Expand4 β pJet sJet s) := by
  have hdtBi : ∀ i : Fin d,
      dtFormal (formalBi s i).r =
        diFormal i (formalBt s).r - (diFormal i s.gaugeT.r - dtFormal (s.gaugeX i).r) := by
    intro i
    simp only [formalBt_r, formalBi_r, map_add, dtFormal_diFormal]
    abel
  let bat := (formalBt s).a
  let bi (i : Fin d) := formalBi s i
  have hibp : ∀ (g : FormalField d), IsAsymptoticallyStaticFormal g → IsDtTotalDeriv
      ((∑ i : Fin d, (bi i).r * (g * D_op β (bi i).a - (bi i).a * D_op β g)) +
        ∑ i : Fin d, D2_op β (bi i).a g * dtFormal (bi i).r) := fun g hg ↦ by
    rw [← Finset.sum_add_distrib]
    refine ⟨∑ i : Fin d, (bi i).r * D2_op β (bi i).a g, ?_, ?_⟩
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dtFormal_mul, dtFormal_D2_op, mul_comm (D2_op β (bi i).a g) (dtFormal (bi i).r)]
      abel
    · refine isTimeVanishingFormal_sum _ _ fun i _ ↦ ?_
      exact isAsymptoticallyStaticFormal_mul_isTimeVanishing (hbi_r i)
        (isTimeVanishingFormal_D2_op β (hbi_a i) hg)
  have hdiff :
      quantumLagrangianExpand4 β pJet sJet s - quantumLagrangianMuD2Expand4 β pJet sJet s =
        (Complex.I / β) • ((∑ i : Fin d, (bi i).r *
            (bat * sJet 1 * D_op β (bi i).a - (bi i).a * D_op β (bat * sJet 1))) +
          ∑ i : Fin d, D2_op β (bi i).a (bat * sJet 1) * dtFormal (bi i).r) +
        (Complex.I / (24 * β)) • (hbar d ^ 2 *
          ((∑ i : Fin d, (bi i).r *
              (bat ^ 3 * sJet 3 * D_op β (bi i).a - (bi i).a * D_op β (bat ^ 3 * sJet 3))) +
            ∑ i : Fin d, D2_op β (bi i).a (bat ^ 3 * sJet 3) * dtFormal (bi i).r)) := by
    rw [quantumLagrangianExpand4, quantumLagrangianMuD2Expand4]
    dsimp only [bat, bi]
    simp_rw [← hdtBi]
    simp only [smul_add, mul_add]
    abel
  have hg1 : IsAsymptoticallyStaticFormal (bat * sJet 1) :=
    isAsymptoticallyStaticFormal_mul hbt_a hsJet1
  have hg3 : IsAsymptoticallyStaticFormal (bat ^ 3 * sJet 3) :=
    isAsymptoticallyStaticFormal_mul (isAsymptoticallyStaticFormal_pow 3 hbt_a) hsJet3
  have hc24 : (Complex.I / (24 * β) : ℂ) = (Complex.I / β) * (1 / 24 : ℂ) := by
    field_simp [hβ]
  rw [hdiff, hc24]
  refine isDtTotalDeriv_add (isDtTotalDeriv_smul _ (hibp _ hg1)) ?_
  rcases hibp (bat ^ 3 * sJet 3) hg3 with ⟨u, hu, hu_van⟩
  refine ⟨((Complex.I / β) * (1 / 24 : ℂ)) • (hbar d ^ 2 * u), by
    rw [map_smul, dtFormal_hbar_pow, ← hu],
    isTimeVanishingFormal_smul _ ?_⟩
  rw [sq, mul_assoc]
  exact isTimeVanishingFormal_hbar_mul (isTimeVanishingFormal_hbar_mul hu_van)

end

end CompleteQuantumAction

end Papers.arxiv_2601_22140
