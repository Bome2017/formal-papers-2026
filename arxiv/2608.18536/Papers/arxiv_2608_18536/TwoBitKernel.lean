module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.ChainDefs
public import Papers.arxiv_2608_18536.SecondMoment
public import Papers.arxiv_2608_18536.SkolemNoether

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-!
# Induced Two-Bit Kernel $K_{p_2}$ and Reversibility (Lemma 2.2)

This module constructs the induced two-bit transition kernel $K_{p_2}$ from any two-qubit gate
distribution $p_2$, together with bounded real `PMF` expectation utilities, and proves Lemma 2.2
(`\label{lem:K'-reversible}`, lines 464–504) of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and
Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings*
(`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.summable_pmf_mul_bounded_real`,
  `Papers.arxiv_2608_18536.tsum_pmf_bind_bounded_real`,
  `Papers.arxiv_2608_18536.tsum_pmf_map_eq`: bounded real-valued `PMF` expectation helpers.
* `Papers.arxiv_2608_18536.twoBitToFin2`, `Papers.arxiv_2608_18536.twoBitEquiv`:
  canonical equivalence `(Bool × Bool) ≃ (Fin 2 → Bool)`.
* `Papers.arxiv_2608_18536.twoBitKernelFromDist`,
  `Papers.arxiv_2608_18536.isReversibleTwoBitKernel_twoBitKernelFromDist`: the two-bit transition
  kernel $K_{p_2}$ and Lemma 2.2 proving that $K_{p_2}$ satisfies `IsReversibleTwoBitKernel`
  under `UniversalityConditions p₂`.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 2.2 (lines 452–461): `twoBitKernelFromDist`.
  - Section 2.2, Lemma 2.2 (`\label{lem:K'-reversible}`, lines 464–504):
    `isReversibleTwoBitKernel_twoBitKernelFromDist`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Finset

namespace Papers.arxiv_2608_18536

/-! ### 1. Real `PMF` Expectation Helpers -/

private lemma pmf_summable_toReal' {α : Type*} (p : PMF α) : Summable fun a ↦ (p a).toReal :=
  ENNReal.summable_toReal (by simp [p.tsum_coe])

private lemma pmf_tsum_toReal' {α : Type*} (p : PMF α) : ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

/-- Summability of `fun a ↦ (p a).toReal * g a` for any bounded real function on `p.support`. -/
lemma summable_pmf_mul_bounded_real {α : Type*} (p : PMF α) (g : α → ℝ) (C : ℝ)
    (hg : ∀ a ∈ p.support, |g a| ≤ C) :
    Summable fun a ↦ (p a).toReal * g a := by
  have hC : 0 ≤ C := by
    obtain ⟨a₀, ha₀⟩ := p.support_nonempty
    exact (abs_nonneg (g a₀)).trans (hg a₀ ha₀)
  refine ((pmf_summable_toReal' p).mul_right C).of_norm_bounded fun a ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (hg a ha) ENNReal.toReal_nonneg
  · have h0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [h0]

/-- Fubini / tower identity for expectations of bounded real functions over `PMF.bind`. -/
lemma tsum_pmf_bind_bounded_real {α β : Type*} (p : PMF α) (q : α → PMF β)
    (g : β → ℝ) (C : ℝ) (hg : ∀ a ∈ p.support, ∀ b ∈ (q a).support, |g b| ≤ C) :
    ∑' b : β, ((p.bind q) b).toReal * g b =
      ∑' a : α, (p a).toReal * ∑' b : β, (q a b).toReal * g b := by
  have hc := tsum_pmf_bind_bounded p q (fun b ↦ (g b : ℂ)) C fun a ha b hb ↦ by
    simpa [Complex.norm_real] using hg a ha b hb
  have hcL : Summable fun b : β ↦ ((p.bind q b).toReal : ℂ) * (g b : ℂ) := by
    refine summable_pmf_mul_bounded (p.bind q) (fun b ↦ (g b : ℂ)) C fun b hb ↦ ?_
    rw [PMF.mem_support_bind_iff] at hb
    rcases hb with ⟨a, ha, hqb⟩
    simpa [Complex.norm_real] using hg a ha b hqb
  have hcR : Summable fun a : α ↦
      ((p a).toReal : ℂ) * ∑' b : β, ((q a b).toReal : ℂ) * (g b : ℂ) := by
    have hC0 : 0 ≤ C := by
      obtain ⟨a₀, ha₀⟩ := p.support_nonempty
      obtain ⟨b₀, hb₀⟩ := (q a₀).support_nonempty
      exact (abs_nonneg _).trans (hg a₀ ha₀ b₀ hb₀)
    refine ((pmf_summable_toReal' p).mul_right C).of_norm_bounded fun a ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    by_cases ha : a ∈ p.support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hc_in : Summable fun b : β ↦ ((q a b).toReal : ℂ) * (g b : ℂ) :=
        summable_pmf_mul_bounded (q a) (fun b ↦ (g b : ℂ)) C fun b hb ↦ by
          simpa [Complex.norm_real] using hg a ha b hb
      refine (norm_tsum_le_tsum_norm hc_in.norm).trans ?_
      have hle : ∀ b : β, ‖((q a b).toReal : ℂ) * (g b : ℂ)‖ ≤ (q a b).toReal * C := fun b ↦ by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ENNReal.toReal_nonneg]
        by_cases hb : b ∈ (q a).support
        · exact mul_le_mul_of_nonneg_left (hg a ha b hb) ENNReal.toReal_nonneg
        · have h0 : q a b = 0 := by simpa [PMF.mem_support_iff] using hb
          simp [h0]
      exact (Summable.tsum_le_tsum hle hc_in.norm
        ((pmf_summable_toReal' (q a)).mul_right C)).trans
        (by rw [tsum_mul_right, pmf_tsum_toReal', one_mul])
    · have h0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
      simp [h0]
  have hre := congrArg Complex.reCLM hc
  rw [Complex.reCLM.map_tsum hcL, Complex.reCLM.map_tsum hcR] at hre
  dsimp only [Complex.reCLM_apply] at hre
  have hL : (∑' b : β, (((p.bind q b).toReal : ℂ) * (g b : ℂ)).re) =
      ∑' b : β, (p.bind q b).toReal * g b := tsum_congr fun b ↦ by simp
  have hR :
      (∑' a : α, (((p a).toReal : ℂ) * ∑' b : β, ((q a b).toReal : ℂ) * (g b : ℂ)).re) =
        ∑' a : α, (p a).toReal * ∑' b : β, (q a b).toReal * g b := by
    refine tsum_congr fun a ↦ ?_
    by_cases ha : a ∈ p.support
    · have hc_in : Summable fun b : β ↦ ((q a b).toReal : ℂ) * (g b : ℂ) :=
        summable_pmf_mul_bounded (q a) (fun b ↦ (g b : ℂ)) C fun b hb ↦ by
          simpa [Complex.norm_real] using hg a ha b hb
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← Complex.reCLM_apply, Complex.reCLM.map_tsum hc_in]
      dsimp only [Complex.reCLM_apply]
      congr 1; exact tsum_congr fun b ↦ by simp
    · have h0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
      simp [h0]
  exact hL.symm.trans (hre.trans hR)

/-- Pushforward formula for expectations of bounded real functions over `PMF.map`. -/
lemma tsum_pmf_map_eq {α β : Type*} (p : PMF α) (f : α → β) (g : β → ℝ) (C : ℝ)
    (hg : ∀ a ∈ p.support, |g (f a)| ≤ C) :
    ∑' b : β, (PMF.map f p b).toReal * g b = ∑' a : α, (p a).toReal * g (f a) := by
  have hmap : PMF.map f p = p.bind fun a ↦ PMF.pure (f a) := rfl
  rw [hmap]
  have hb := tsum_pmf_bind_bounded_real p (fun a ↦ PMF.pure (f a)) g C fun a ha b hb ↦ by
    rw [PMF.mem_support_pure_iff] at hb; subst hb; exact hg a ha
  refine hb.trans (tsum_congr fun a ↦ ?_)
  rw [tsum_eq_single (f a) (fun b hb ↦ by simp [PMF.pure_apply, hb])]
  simp

/-- Product expectation formula for independent coordinates sampled from `pmfFinPi`. -/
lemma tsum_pmfFinPi_prod {α : Type*} :
    ∀ {m : ℕ} (p : Fin m → PMF α) (f : Fin m → α → ℝ) (C : Fin m → ℝ),
      (∀ i a, a ∈ (p i).support → |f i a| ≤ C i) →
      ∑' x : Fin m → α, (pmfFinPi p x).toReal * ∏ i : Fin m, f i (x i) =
        ∏ i : Fin m, ∑' a : α, (p i a).toReal * f i a
  | 0, p, f, _, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, tsum_eq_single Fin.elim0]
    · simp [pmfFinPi_zero]
    · intro x hx; exact (hx (Subsingleton.elim x Fin.elim0)).elim
  | m + 1, p, f, C, hf => by
    have hC : ∀ i : Fin (m + 1), 0 ≤ C i := fun i ↦ by
      obtain ⟨a₀, ha₀⟩ := (p i).support_nonempty
      exact (abs_nonneg _).trans (hf i a₀ ha₀)
    have hB_bound : ∀ x₀ ∈ (p 0).support,
        ∀ x ∈ ((pmfFinPi fun i : Fin m ↦ p i.succ).bind fun xs ↦ PMF.pure (Fin.cons x₀ xs)).support,
          |∏ i : Fin (m + 1), f i (x i)| ≤ ∏ i : Fin (m + 1), C i := by
      intro x₀ hx₀ x hx
      rw [PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨xs, hxs, hxp⟩
      rw [PMF.mem_support_pure_iff] at hxp
      subst hxp
      rw [pmfFinPi_mem_support_iff] at hxs
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      exact Fin.cases (hf 0 x₀ hx₀) (fun j ↦ hf j.succ (xs j) (hxs j)) i
    rw [pmfFinPi_succ]
    rw [tsum_pmf_bind_bounded_real (p 0)
      (fun x₀ ↦ (pmfFinPi fun i : Fin m ↦ p i.succ).bind fun xs ↦ PMF.pure (Fin.cons x₀ xs))
      (fun x ↦ ∏ i : Fin (m + 1), f i (x i)) (∏ i : Fin (m + 1), C i) hB_bound]
    have hinner (x₀ : α) :
        (p 0 x₀).toReal *
            ∑' x : Fin (m + 1) → α,
              (((pmfFinPi fun i : Fin m ↦ p i.succ).bind
                fun xs ↦ PMF.pure (Fin.cons x₀ xs)) x).toReal *
                ∏ i : Fin (m + 1), f i (x i) =
          ((p 0 x₀).toReal * f 0 x₀) *
            ∏ i : Fin m, ∑' a : α, (p i.succ a).toReal * f i.succ a := by
      by_cases hx₀ : x₀ ∈ (p 0).support
      · have hpure := tsum_pmf_bind_bounded_real (pmfFinPi fun i : Fin m ↦ p i.succ)
          (fun xs ↦ PMF.pure (Fin.cons x₀ xs)) (fun x ↦ ∏ i : Fin (m + 1), f i (x i))
          (∏ i : Fin (m + 1), C i) fun xs hxs x hx ↦ hB_bound x₀ hx₀ x
            ((PMF.mem_support_bind_iff _ _ _).mpr ⟨xs, hxs, hx⟩)
        rw [hpure]
        have hcol (xs : Fin m → α) :
            (∑' x : Fin (m + 1) → α,
              (PMF.pure (Fin.cons x₀ xs) x).toReal * ∏ i : Fin (m + 1), f i (x i)) =
            f 0 x₀ * ∏ i : Fin m, f i.succ (xs i) := by
          rw [tsum_eq_single (Fin.cons x₀ xs)]
          · simp [Fin.prod_univ_succ]
          · intro x hx; simp [PMF.pure_apply, hx]
        simp_rw [hcol, mul_left_comm _ (f 0 x₀)]
        rw [tsum_mul_left, tsum_pmfFinPi_prod (fun i ↦ p i.succ) (fun i ↦ f i.succ)
          (fun i ↦ C i.succ) (fun i ↦ hf i.succ)]
        ring
      · have h0 : p 0 x₀ = 0 := by simpa [PMF.mem_support_iff] using hx₀
        simp [h0]
    simp_rw [hinner, tsum_mul_right, Fin.prod_univ_succ]

/-! ### 2. Two-Bit Encoding and Induced Kernel $K_{p_2}$ (Lemma 2.2) -/

/-- Canonical conversion `Bool × Bool → (Fin 2 → Bool)` sending `(b₀, b₁)` to `![b₀, b₁]`. -/
def twoBitToFin2 (p : Bool × Bool) : Fin 2 → Bool := fun a ↦ if a = 0 then p.1 else p.2

/-- Value of `twoBitToFin2` on coordinate `0`. -/
@[simp] lemma twoBitToFin2_zero (p : Bool × Bool) : twoBitToFin2 p 0 = p.1 := rfl

/-- Value of `twoBitToFin2` on coordinate `1`. -/
@[simp] lemma twoBitToFin2_one (p : Bool × Bool) : twoBitToFin2 p 1 = p.2 := rfl

/-- Injectivity of `twoBitToFin2`. -/
lemma twoBitToFin2_injective : Function.Injective twoBitToFin2 := by
  intro p q h; exact Prod.ext (congrFun h 0) (congrFun h 1)

/-- Equality characterization for `twoBitToFin2`. -/
@[simp] lemma twoBitToFin2_eq_iff (p q : Bool × Bool) : twoBitToFin2 p = twoBitToFin2 q ↔ p = q :=
  twoBitToFin2_injective.eq_iff

private lemma twoBitToFin2_false_false :
    twoBitToFin2 (false, false) = fun _ : Fin 2 ↦ false := by
  ext i; fin_cases i <;> rfl

/-- Equivalence between `Bool × Bool` and `Fin 2 → Bool`. -/
def twoBitEquiv : Bool × Bool ≃ (Fin 2 → Bool) where
  toFun := twoBitToFin2
  invFun f := (f 0, f 1)
  left_inv p := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl

/-- Equivalence `bitStringWeight (twoBitToFin2 p) = twoBitWeight p`. -/
lemma bitStringWeight_twoBitToFin2 (p : Bool × Bool) :
    bitStringWeight (twoBitToFin2 p) = twoBitWeight p := by
  rw [bitStringWeight_eq_sum_ite, Fin.sum_univ_two, twoBitWeight_def]
  simp [twoBitToFin2]

private lemma twoBitWeight_symm_pauliBinarySupport (ν : Fin 2 → Fin 4) :
    twoBitWeight (twoBitEquiv.symm (pauliBinarySupport ν)) = pauliWeight ν := by
  rw [twoBitWeight_def, pauliWeight_def, pauliSupport_def, Finset.card_filter, Fin.sum_univ_two]
  simp [twoBitEquiv]

/-- Two-bit transition kernel $K_{p_2}(x, y)$ induced by a two-qubit gate distribution $p_2$:
$K_{p_2}(x, y) = 3^{-w(x)} \sum_{\nu : b(\nu) = x}
\mathbb{E}_{U \sim p_2}[\mathbf{1}\{b(U \cdot \nu) = y\}]$. -/
def twoBitKernelFromDist (p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ))
    (x y : Bool × Bool) : ℝ :=
  ((3 : ℝ) ^ twoBitWeight x)⁻¹ *
    ∑ ν ∈ Finset.univ.filter (fun ν : Fin 2 → Fin 4 ↦ pauliBinarySupport ν = twoBitToFin2 x),
      ∑' U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
        if pauliBinarySupport (cliffordConjIndex U ν) = twoBitToFin2 y then (p₂ U).toReal else 0

/-- Definitional unfolding of `twoBitKernelFromDist`. -/
lemma twoBitKernelFromDist_def (p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ))
    (x y : Bool × Bool) :
    twoBitKernelFromDist p₂ x y =
      ((3 : ℝ) ^ twoBitWeight x)⁻¹ *
        ∑ ν ∈ Finset.univ.filter
            (fun ν : Fin 2 → Fin 4 ↦ pauliBinarySupport ν = twoBitToFin2 x),
          ∑' U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
            if pauliBinarySupport (cliffordConjIndex U ν) = twoBitToFin2 y then
              (p₂ U).toReal
            else 0 := rfl

private lemma isClifford_of_areProjectivelyEq {n : ℕ}
    {U V : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hUV : AreProjectivelyEq U V) (hU : IsClifford U) : IsClifford V := by
  rcases hUV with ⟨z, hz, rfl⟩
  have hzi : ‖z⁻¹‖ = 1 := by simp [hz]
  have hV : V = z⁻¹ • (z • V) := by
    rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)),
      one_smul]
  rw [hV]; exact hU.smul_of_norm_eq_one hzi

private lemma cliffordConjIndex_of_areProjectivelyEq {n : ℕ}
    {U V : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hUV : AreProjectivelyEq U V) (hU : IsClifford U) (ν : Fin n → Fin 4) :
    cliffordConjIndex V ν = cliffordConjIndex U ν := by
  have hV := isClifford_of_areProjectivelyEq hUV hU
  rcases hUV with ⟨z, hz, rfl⟩
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  have hconj : (z • V) * pauliString ν * (z • V)ᴴ = V * pauliString ν * Vᴴ := by
    rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
      mul_comm (star z) z, hzz, one_smul]
  have heq : (z • V) * pauliString ν * (z • V)ᴴ =
      (if cliffordConjSign V ν then (-1 : ℂ) else 1) • pauliString (cliffordConjIndex V ν) :=
    hconj.trans (hV.conj_pauliString ν)
  exact (hU.cliffordConj_eq_of_eq heq).2.symm

private def projCliffordConjIndex {n : ℕ} (m : ProjectiveMatrix (Fin n → Fin 2))
    (ν : Fin n → Fin 4) : Fin n → Fin 4 :=
  cliffordConjIndex (Quotient.out m) ν

private lemma projCliffordConjIndex_toProjMatrix {n : ℕ}
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hU : IsClifford U) (ν : Fin n → Fin 4) :
    projCliffordConjIndex (toProjMatrix U) ν = cliffordConjIndex U ν := by
  have hout : AreProjectivelyEq U (Quotient.out (toProjMatrix U)) :=
    toProjMatrix_eq_iff.mp (Quotient.out_eq (toProjMatrix U)).symm
  exact cliffordConjIndex_of_areProjectivelyEq hout hU ν

private lemma tsum_pmf_cliffordConjIndex_comm
    {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)} (hp₂ : UniversalityConditions p₂)
    (ν μ : Fin 2 → Fin 4) :
    (∑' U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
      if cliffordConjIndex U ν = μ then (p₂ U).toReal else 0) =
    ∑' U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
      if cliffordConjIndex U μ = ν then (p₂ U).toReal else 0 := by
  let q := PMF.map (toProjMatrix (α := Fin 2 → Fin 2)) p₂
  have hrewrite (a b : Fin 2 → Fin 4) :
      (∑' U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
        if cliffordConjIndex U a = b then (p₂ U).toReal else 0) =
      ∑' m : ProjectiveMatrix (Fin 2 → Fin 2),
        (q m).toReal * (if projCliffordConjIndex m a = b then 1 else 0) := by
    rw [tsum_pmf_map_eq p₂ toProjMatrix (fun m ↦ if projCliffordConjIndex m a = b then 1 else 0)
      1 (fun _ _ ↦ by split_ifs <;> norm_num)]
    refine tsum_congr fun U ↦ ?_
    by_cases hU : U ∈ p₂.support
    · rw [projCliffordConjIndex_toProjMatrix (hp₂.supp_clifford U hU)]
      split_ifs <;> ring
    · have h0 : p₂ U = 0 := by simpa [PMF.mem_support_iff] using hU
      simp [h0]
  rw [hrewrite ν μ, hrewrite μ ν]
  conv_lhs => dsimp only [q]; rw [← hp₂.reversible]
  rw [tsum_pmf_map_eq q star (fun m ↦ if projCliffordConjIndex m ν = μ then 1 else 0) 1
    (fun _ _ ↦ by split_ifs <;> norm_num)]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m ∈ q.support
  · rw [PMF.mem_support_map_iff] at hm
    rcases hm with ⟨U, hU, rfl⟩
    have hUc := hp₂.supp_clifford U hU
    rw [← toProjMatrix_conjTranspose, projCliffordConjIndex_toProjMatrix hUc.conjTranspose,
      projCliffordConjIndex_toProjMatrix hUc]
    have heq : (cliffordConjIndex Uᴴ ν = μ) ↔ (cliffordConjIndex U μ = ν) :=
      ⟨fun h ↦ by rw [← h, cliffordConjIndex_apply_conjTranspose hUc],
       fun h ↦ by rw [← h, cliffordConjIndex_conjTranspose_apply hUc]⟩
    simp [heq]
  · have h0 : q m = 0 := by simpa [PMF.mem_support_iff] using hm
    simp [h0]

private lemma card_filter_pauliBinarySupport_twoBitToFin2 (p : Bool × Bool) :
    (Finset.univ.filter (fun ν : Fin 2 → Fin 4 ↦
      pauliBinarySupport ν = twoBitToFin2 p)).card = 3 ^ twoBitWeight p := by
  have h4 : ∀ (a : Fin 4) (b : Bool),
      (decide (a ≠ 0) = b) ↔ a ∈ (if b then ({1, 2, 3} : Finset (Fin 4)) else {0}) := by decide
  have hpi :
      (Finset.univ.filter (fun ν : Fin 2 → Fin 4 ↦ pauliBinarySupport ν = twoBitToFin2 p)) =
        Fintype.piFinset
          (fun i ↦ if twoBitToFin2 p i then ({1, 2, 3} : Finset (Fin 4)) else {0}) := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
      pauliBinarySupport_apply, Fintype.mem_piFinset]
    exact forall_congr' fun i ↦ h4 (ν i) (twoBitToFin2 p i)
  rw [hpi, Fintype.card_piFinset]
  have hprod :
      (∏ i : Fin 2, (if twoBitToFin2 p i then ({1, 2, 3} : Finset (Fin 4)) else {0}).card) =
        ∏ i : Fin 2, 3 ^ (if twoBitToFin2 p i then 1 else 0) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_; cases twoBitToFin2 p i <;> simp
  rw [hprod, Finset.prod_pow_eq_pow_sum, ← bitStringWeight_eq_sum_ite,
    bitStringWeight_twoBitToFin2]

/-- **Lemma 2.2 (`\label{lem:K'-reversible}`, lines 464–504)**: if a two-qubit Clifford
distribution $p_2$ satisfies `UniversalityConditions` (bi-invariance, positive entanglement, and
reversibility), then the induced two-bit kernel $K_{p_2}$ satisfies `IsReversibleTwoBitKernel`
(detailed balance with respect to $\pi' = (1/5, 1/5, 3/5)$ and $1/3 \le p_{11 \to 11} < 1$). -/
theorem isReversibleTwoBitKernel_twoBitKernelFromDist
    {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)} (hp₂ : UniversalityConditions p₂) :
    IsReversibleTwoBitKernel (twoBitKernelFromDist p₂) := by
  have hnonneg : ∀ p q, 0 ≤ twoBitKernelFromDist p₂ p q := fun p q ↦ by
    rw [twoBitKernelFromDist_def]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ν _ ↦ tsum_nonneg fun U ↦ ?_)
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hrow : ∀ p, ∑ q : Bool × Bool, twoBitKernelFromDist p₂ p q = 1 := fun p ↦ by
    simp_rw [twoBitKernelFromDist_def, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ ν : Fin 2 → Fin 4,
        (∑ q : Bool × Bool, ∑' U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
          if pauliBinarySupport (cliffordConjIndex U ν) = twoBitToFin2 q then
            (p₂ U).toReal
          else 0) = 1 := fun ν ↦ by
      have hs (q : Bool × Bool) : Summable fun U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ ↦
          if pauliBinarySupport (cliffordConjIndex U ν) = twoBitToFin2 q then
            (p₂ U).toReal
          else 0 := by
        refine (pmf_summable_toReal' p₂).of_nonneg_of_le (fun U ↦ by split_ifs <;> positivity)
          fun U ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      rw [← Summable.tsum_finsetSum fun q _ ↦ hs q]
      have huniq : ∀ U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
          (∑ q : Bool × Bool,
            if pauliBinarySupport (cliffordConjIndex U ν) = twoBitToFin2 q then
              (p₂ U).toReal
            else 0) = (p₂ U).toReal := fun U ↦ by
        let q₀ := twoBitEquiv.symm (pauliBinarySupport (cliffordConjIndex U ν))
        rw [Finset.sum_eq_single q₀]
        · have hq₀ : twoBitToFin2 q₀ = pauliBinarySupport (cliffordConjIndex U ν) :=
            twoBitEquiv.apply_symm_apply _
          simp [hq₀]
        · intro q _ hq
          have hne : pauliBinarySupport (cliffordConjIndex U ν) ≠ twoBitToFin2 q := fun h ↦
            hq (twoBitEquiv.eq_symm_apply.mpr h.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [huniq, pmf_tsum_toReal']
    rw [Finset.sum_congr rfl fun ν _ ↦ hinner ν, Finset.sum_const,
      card_filter_pauliBinarySupport_twoBitToFin2, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
  have hz0 : twoBitKernelFromDist p₂ (false, false) (false, false) = 1 := by
    rw [twoBitKernelFromDist_def, twoBitWeight_false_false, pow_zero, inv_one, one_mul]
    have hfilt : Finset.univ.filter (fun ν : Fin 2 → Fin 4 ↦
        pauliBinarySupport ν = twoBitToFin2 (false, false)) = {0} := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff,
        pauliBinarySupport_apply, twoBitToFin2_false_false]
      constructor
      · intro h i; have hi := h i; simpa using hi
      · intro h i; rw [h]; simp
    rw [hfilt, Finset.sum_singleton]
    have hts : ∀ U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
        (if pauliBinarySupport (cliffordConjIndex U 0) = twoBitToFin2 (false, false) then
          (p₂ U).toReal else 0) = (p₂ U).toReal := fun U ↦ by
      by_cases hU : U ∈ p₂.support
      · rw [cliffordConjIndex_zero (hp₂.supp_clifford U hU), pauliBinarySupport_zero,
          twoBitToFin2_false_false]
        simp
      · have h0 : p₂ U = 0 := by simpa [PMF.mem_support_iff] using hU
        simp [h0]
    simp_rw [hts, pmf_tsum_toReal']
  have hnz0 : ∀ p, p ≠ (false, false) → twoBitKernelFromDist p₂ p (false, false) = 0 := by
    intro p hp
    rw [twoBitKernelFromDist_def]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ν hν ↦ ?_)
    have hν0 : ν ≠ 0 := by
      intro h0; subst h0
      have hb := (Finset.mem_filter.mp hν).2
      rw [pauliBinarySupport_zero, ← twoBitToFin2_false_false, twoBitToFin2_eq_iff] at hb
      exact hp hb.symm
    have hts : ∀ U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
        (if pauliBinarySupport (cliffordConjIndex U ν) = twoBitToFin2 (false, false) then
          (p₂ U).toReal else 0) = 0 := fun U ↦ by
      by_cases hU : U ∈ p₂.support
      · have hne : pauliBinarySupport (cliffordConjIndex U ν) ≠ twoBitToFin2 (false, false) := by
          intro h
          have h0 : cliffordConjIndex U ν = 0 := by
            funext i; have hi := congrFun h i
            simp only [pauliBinarySupport_apply, twoBitToFin2_false_false,
              decide_eq_false_iff_not, not_not] at hi
            exact hi
          exact hν0 ((cliffordConjIndex_eq_zero_iff (hp₂.supp_clifford U hU)).mp h0)
        simp [hne]
      · have h0 : p₂ U = 0 := by simpa [PMF.mem_support_iff] using hU
        simp [h0]
    simp_rw [hts, tsum_zero]
  have hdb_raw (p q : Bool × Bool) :
      (3 : ℝ) ^ twoBitWeight p * twoBitKernelFromDist p₂ p q =
        (3 : ℝ) ^ twoBitWeight q * twoBitKernelFromDist p₂ q p := by
    have hexp (a b : Bool × Bool) :
        (3 : ℝ) ^ twoBitWeight a * twoBitKernelFromDist p₂ a b =
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin 2 → Fin 4 ↦
            pauliBinarySupport ν = twoBitToFin2 a),
            ∑ μ ∈ Finset.univ.filter (fun μ : Fin 2 → Fin 4 ↦
              pauliBinarySupport μ = twoBitToFin2 b),
              ∑' U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
                if cliffordConjIndex U ν = μ then (p₂ U).toReal else 0 := by
      rw [twoBitKernelFromDist_def, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      have hs (μ : Fin 2 → Fin 4) :
          Summable fun U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ ↦
            if cliffordConjIndex U ν = μ then (p₂ U).toReal else 0 := by
        refine (pmf_summable_toReal' p₂).of_nonneg_of_le (fun U ↦ by split_ifs <;> positivity)
          fun U ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      rw [← Summable.tsum_finsetSum fun μ _ ↦ hs μ]
      refine tsum_congr fun U ↦ ?_
      by_cases hU : pauliBinarySupport (cliffordConjIndex U ν) = twoBitToFin2 b
      · simp only [hU, ↓reduceIte]
        rw [Finset.sum_eq_single (cliffordConjIndex U ν)]
        · simp
        · intro μ _ hμ; simp [Ne.symm hμ]
        · intro hn; exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)).elim
      · simp only [hU, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun μ hμ ↦ ?_
        have hne : cliffordConjIndex U ν ≠ μ :=
          fun heq ↦ hU (heq ▸ (Finset.mem_filter.mp hμ).2)
        simp [hne]
    rw [hexp p q, hexp q p, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    exact tsum_pmf_cliffordConjIndex_comm hp₂ ν μ
  have hdb : ∀ p q, p ≠ (false, false) → q ≠ (false, false) →
      twoBitStatDist p * twoBitKernelFromDist p₂ p q =
        twoBitStatDist q * twoBitKernelFromDist p₂ q p := fun p q hp hq ↦ by
    rw [twoBitStatDist_eq_three_pow_div_fifteen hp, twoBitStatDist_eq_three_pow_div_fifteen hq,
      div_mul_eq_mul_div, div_mul_eq_mul_div, hdb_raw p q]
  have hp11_ge_third : 1 / 3 ≤ twoBitKernelFromDist p₂ (true, true) (true, true) := by
    have h01 : twoBitKernelFromDist p₂ (false, true) (true, true) =
        3 * twoBitKernelFromDist p₂ (true, true) (false, true) := by
      have h := hdb_raw (false, true) (true, true)
      simp only [twoBitWeight_false_true, twoBitWeight_true_true] at h; linarith
    have h10 : twoBitKernelFromDist p₂ (true, false) (true, true) =
        3 * twoBitKernelFromDist p₂ (true, true) (true, false) := by
      have h := hdb_raw (true, false) (true, true)
      simp only [twoBitWeight_true_false, twoBitWeight_true_true] at h; linarith
    have hrow11 := hrow (true, true)
    rw [Fintype.sum_prod_type] at hrow11
    simp only [Fintype.sum_bool, hnz0 (true, true) (by decide)] at hrow11
    have hle01 : twoBitKernelFromDist p₂ (false, true) (true, true) ≤ 1 := by
      rw [← hrow (false, true)]
      exact Finset.single_le_sum (fun r _ ↦ hnonneg _ r) (Finset.mem_univ _)
    have hle10 : twoBitKernelFromDist p₂ (true, false) (true, true) ≤ 1 := by
      rw [← hrow (true, false)]
      exact Finset.single_le_sum (fun r _ ↦ hnonneg _ r) (Finset.mem_univ _)
    linarith
  have hp11_pos : 0 < twoBitKernelFromDist p₂ (true, true) (true, true) := by linarith
  have hp11_lt_one : twoBitKernelFromDist p₂ (true, true) (true, true) < 1 := by
    obtain ⟨U₀, hU₀_supp, hEnt⟩ := hp₂.pos_entangling
    have hU₀c := hp₂.supp_clifford U₀ hU₀_supp
    obtain ⟨_, ν₀, hν₀_w1, hν₀_w2⟩ := (isEntanglingGate2_iff_isEntanglingClifford2 hU₀c).mp hEnt
    let x := twoBitEquiv.symm (pauliBinarySupport ν₀)
    have hx_w : twoBitWeight x = 1 := by
      dsimp [x]; rw [twoBitWeight_symm_pauliBinarySupport, hν₀_w1]
    have hx_ne : x ≠ (false, false) := by
      intro h; rw [h, twoBitWeight_false_false] at hx_w; exact one_ne_zero hx_w.symm
    have hμ₀_b : pauliBinarySupport (cliffordConjIndex U₀ ν₀) = twoBitToFin2 (true, true) := by
      ext i
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      have hnz : pauliWeight (cliffordConjIndex U₀ ν₀) = 2 := hν₀_w2
      rw [pauliWeight_def, pauliSupport_def, Finset.card_filter, Fin.sum_univ_two] at hnz
      have h0 : cliffordConjIndex U₀ ν₀ 0 ≠ 0 := by
        intro h0; simp [h0] at hnz; split_ifs at hnz; omega
      have h1 : cliffordConjIndex U₀ ν₀ 1 ≠ 0 := by
        intro h1; simp [h1] at hnz; split_ifs at hnz; omega
      rcases hi with rfl | rfl <;> simp [h0, h1]
    have hts_pos : 0 < ∑' U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
        if pauliBinarySupport (cliffordConjIndex U ν₀) = twoBitToFin2 (true, true) then
          (p₂ U).toReal else 0 := by
      have hs : Summable fun U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ ↦
          if pauliBinarySupport (cliffordConjIndex U ν₀) = twoBitToFin2 (true, true) then
            (p₂ U).toReal else 0 := by
        refine (pmf_summable_toReal' p₂).of_nonneg_of_le (fun U ↦ by split_ifs <;> positivity)
          fun U ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      have hU₀_pos : 0 < (p₂ U₀).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hU₀_supp) (p₂.apply_ne_top U₀)
      have hle := hs.le_tsum U₀ fun U _ ↦ by split_ifs <;> positivity
      simp only [hμ₀_b, ↓reduceIte] at hle
      exact hU₀_pos.trans_le hle
    have hKx_pos : 0 < twoBitKernelFromDist p₂ x (true, true) := by
      rw [twoBitKernelFromDist_def]
      have hfilt : ν₀ ∈ Finset.univ.filter (fun ν : Fin 2 → Fin 4 ↦
          pauliBinarySupport ν = twoBitToFin2 x) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change pauliBinarySupport ν₀ = twoBitEquiv x
        dsimp [x]
        exact (twoBitEquiv.apply_symm_apply _).symm
      refine mul_pos (by positivity) (hts_pos.trans_le (Finset.single_le_sum
        (f := fun ν : Fin 2 → Fin 4 ↦ ∑' U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
          if pauliBinarySupport (cliffordConjIndex U ν) = twoBitToFin2 (true, true) then
            (p₂ U).toReal else 0)
        (fun ν _ ↦ tsum_nonneg fun U ↦ by split_ifs <;> positivity) hfilt))
    have hK11x_pos : 0 < twoBitKernelFromDist p₂ (true, true) x := by
      have h := hdb_raw x (true, true)
      have hL : 0 < (3 : ℝ) ^ twoBitWeight x * twoBitKernelFromDist p₂ x (true, true) :=
        mul_pos (by positivity) hKx_pos
      rw [h] at hL
      exact pos_of_mul_pos_right hL (by positivity)
    have hrow11 := hrow (true, true)
    have hsum_ge : twoBitKernelFromDist p₂ (true, true) x +
        twoBitKernelFromDist p₂ (true, true) (true, true) ≤ 1 := by
      rw [← hrow11]
      have hne_xt : x ≠ (true, true) := fun h ↦ by
        rw [h, twoBitWeight_true_true] at hx_w; omega
      have hsub : ({x, (true, true)} : Finset (Bool × Bool)) ⊆ Finset.univ := Finset.subset_univ _
      refine (le_of_eq ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦
        hnonneg _ r)
      rw [Finset.sum_pair hne_xt]
    linarith
  exact ⟨hnonneg, hrow, hz0, hnz0, hdb, hp11_pos, hp11_lt_one⟩

end Papers.arxiv_2608_18536
