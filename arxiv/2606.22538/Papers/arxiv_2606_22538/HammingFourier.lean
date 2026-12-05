module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "The Quantum
   Hamming Bound in Arbitrary Local Dimension", arXiv:2606.22538,
   https://arxiv.org/abs/2606.22538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22538.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Weyl–Heisenberg Error Basis and Two-Center Hamming Fourier Inversion (`arXiv:2606.22538`)

This module constructs the discrete additive characters on `ZMod q`, the generalized
Weyl–Heisenberg shift-and-phase operators `weylOp` on `Coding.QuditSpace (ZMod q) ι`, and proves
the two-center Fourier inversion identity `twoCenter_fourier_inversion` (`eq:two-center-fourier`)
in the $Q$-ary Hamming scheme:
$$Q^n c_t^{(Q)}(n, s) = \sum_{i = 0}^n L_t^{(Q, n)}(i)^2 P_i^{(Q)}(s; n).$$

## Main definitions

* `Papers.arxiv_2606_22538.zetaPow`
* `Papers.arxiv_2606_22538.weylPhase`
* `Papers.arxiv_2606_22538.weylOp`

## Main results

* `Papers.arxiv_2606_22538.twoCenter_fourier_inversion`
-/

public section

namespace Papers.arxiv_2606_22538

open Finset

/-! ### 1. Complex Additive Characters on `ZMod q` and Weyl–Heisenberg Error Basis -/

section ZModCharacters

/-- Primitive `q`-th root power `exp(2π i k / q)`. -/
noncomputable def zetaPow (q : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ))

/-- `zetaPow q 0 = 1`. -/
theorem zetaPow_zero (q : ℕ) : zetaPow q 0 = 1 := by
  simp [zetaPow]

private lemma zetaPow_add (q : ℕ) (k l : ℤ) :
    zetaPow q (k + l) = zetaPow q k * zetaPow q l := by
  simp only [zetaPow, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma zetaPow_neg (q : ℕ) (k : ℤ) :
    zetaPow q (-k) = starRingEnd ℂ (zetaPow q k) := by
  simp only [zetaPow, ← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

private lemma zetaPow_sub (q : ℕ) (k l : ℤ) :
    zetaPow q (k - l) = zetaPow q k * starRingEnd ℂ (zetaPow q l) := by
  rw [sub_eq_add_neg, zetaPow_add, zetaPow_neg]

private lemma zetaPow_mul_q (q : ℕ) [NeZero q] (m : ℤ) :
    zetaPow q (m * q) = 1 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [zetaPow]
  rw [show 2 * ↑Real.pi * Complex.I * ((m * q : ℤ) : ℂ) / (q : ℂ) =
      (m : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp [hq]]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma zetaPow_eq_of_zmod_eq {q : ℕ} [NeZero q] {k l : ℤ}
    (h : (k : ZMod q) = (l : ZMod q)) :
    zetaPow q k = zetaPow q l := by
  have hdvd : (q : ℤ) ∣ k - l := (ZMod.intCast_eq_intCast_iff_dvd_sub l k q).mp h.symm
  rcases hdvd with ⟨m, hm⟩
  have hkl : k = l + m * q := by linarith
  rw [hkl, zetaPow_add, zetaPow_mul_q, mul_one]

private lemma zetaPow_zmod_add {q : ℕ} [NeZero q] (x y : ZMod q) :
    zetaPow q ((x + y).val : ℤ) = zetaPow q (x.val : ℤ) * zetaPow q (y.val : ℤ) := by
  rw [← zetaPow_add]
  refine zetaPow_eq_of_zmod_eq ?_
  push_cast
  simp

private lemma zetaPow_zmod_neg {q : ℕ} [NeZero q] (x : ZMod q) :
    zetaPow q ((-x).val : ℤ) = starRingEnd ℂ (zetaPow q (x.val : ℤ)) := by
  rw [← zetaPow_neg]
  refine zetaPow_eq_of_zmod_eq ?_
  push_cast
  simp

private lemma zetaPow_ne_one_of_ne_zero {q : ℕ} [NeZero q] {x : ZMod q} (hx : x ≠ 0) :
    zetaPow q (x.val : ℤ) ≠ 1 := by
  intro h
  rw [zetaPow, Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hq_pos : 0 < q := NeZero.pos q
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (x.val : ℂ) / (q : ℂ) = (n : ℂ) := by
    have h1 : (2 * Real.pi * Complex.I : ℂ) * ((x.val : ℂ) / (q : ℂ)) =
        (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := by
      calc (2 * Real.pi * Complex.I : ℂ) * ((x.val : ℂ) / (q : ℂ))
          = 2 * Real.pi * Complex.I * (x.val : ℂ) / (q : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := by ring
    exact mul_left_cancel₀ hpi h1
  have hx_eq : (x.val : ℂ) = (n : ℂ) * (q : ℂ) := (div_eq_iff hq).mp hmul
  have hx_int : (x.val : ℤ) = n * (q : ℤ) := by exact_mod_cast hx_eq
  have hx_lt : x.val < q := ZMod.val_lt x
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun hv ↦ hx ((ZMod.val_eq_zero x).mp hv)
  have hn_pos : 0 < n := by nlinarith
  have hn_ge : 1 ≤ n := hn_pos
  nlinarith

private lemma sum_zetaPow_mul {q : ℕ} [NeZero q] (x : ZMod q) :
    ∑ b : ZMod q, zetaPow q ((b * x).val : ℤ) = if x = 0 then (q : ℂ) else 0 := by
  split_ifs with hx
  · subst hx
    simp [zetaPow_zero, ZMod.card]
  · set S : ℂ := ∑ b : ZMod q, zetaPow q ((b * x).val : ℤ)
    have hshift : S = zetaPow q (x.val : ℤ) * S := by
      have hbij : S = ∑ b : ZMod q, zetaPow q (((b + 1) * x).val : ℤ) := by
        symm
        exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ fun _ ↦ rfl
      conv_lhs => rw [hbij]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [add_mul, one_mul, zetaPow_zmod_add, mul_comm]
    have hsub : (1 - zetaPow q (x.val : ℤ)) * S = 0 := by linear_combination hshift
    have hne : (1 - zetaPow q (x.val : ℤ)) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (zetaPow_ne_one_of_ne_zero hx))
    exact (mul_eq_zero.mp hsub).resolve_left hne

/-- Multi-coordinate Weyl character `∏ i, exp(2π i (b i * x i) / q)`. -/
@[expose] noncomputable def weylPhase (q : ℕ) {ι : Type*} [Fintype ι] (b x : ι → ZMod q) : ℂ :=
  ∏ i : ι, zetaPow q ((b i * x i).val : ℤ)

/-- Product expansion of `weylPhase`. -/
theorem weylPhase_eq_prod (q : ℕ) {ι : Type*} [Fintype ι] (b x : ι → ZMod q) :
    weylPhase q b x = ∏ i : ι, zetaPow q ((b i * x i).val : ℤ) :=
  rfl

private lemma weylPhase_zero_left (q : ℕ) {ι : Type*} [Fintype ι] (x : ι → ZMod q) :
    weylPhase q 0 x = 1 := by
  simp [weylPhase, zetaPow_zero]

/-- Multiplicativity of `weylPhase` in the second argument. -/
theorem weylPhase_add_right {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (b x y : ι → ZMod q) :
    weylPhase q b (x + y) = weylPhase q b x * weylPhase q b y := by
  simp only [weylPhase, Pi.add_apply, mul_add, zetaPow_zmod_add, Finset.prod_mul_distrib]

private lemma weylPhase_add_left {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (b₁ b₂ x : ι → ZMod q) :
    weylPhase q (b₁ + b₂) x = weylPhase q b₁ x * weylPhase q b₂ x := by
  simp only [weylPhase, Pi.add_apply, add_mul, zetaPow_zmod_add, Finset.prod_mul_distrib]

/-- Negation conjugates `weylPhase`. -/
theorem weylPhase_neg_right {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (b x : ι → ZMod q) :
    weylPhase q b (-x) = starRingEnd ℂ (weylPhase q b x) := by
  simp only [weylPhase, Pi.neg_apply, mul_neg, zetaPow_zmod_neg, map_prod]

private lemma weylPhase_comm (q : ℕ) {ι : Type*} [Fintype ι] (b x : ι → ZMod q) :
    weylPhase q b x = weylPhase q x b := by
  simp only [weylPhase, mul_comm]

private lemma weylPhase_mul_conj_self {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (b x : ι → ZMod q) :
    weylPhase q b x * starRingEnd ℂ (weylPhase q b x) = 1 := by
  rw [← weylPhase_neg_right, ← weylPhase_add_right, add_neg_cancel]
  simp [weylPhase, zetaPow_zero]

/-- Character orthogonality for `weylPhase` summed over `b : ι → ZMod q`. -/
theorem sum_weylPhase_left {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ZMod q) :
    ∑ b : ι → ZMod q, weylPhase q b x =
      if x = 0 then (q : ℂ) ^ Fintype.card ι else 0 := by
  classical
  have hprod : ∑ b : ι → ZMod q, weylPhase q b x =
      ∏ i : ι, ∑ c : ZMod q, zetaPow q ((c * x i).val : ℤ) := by
    simpa [weylPhase] using (Fintype.prod_sum fun (i : ι) (c : ZMod q) ↦
      zetaPow q ((c * x i).val : ℤ)).symm
  rw [hprod]
  simp_rw [sum_zetaPow_mul]
  by_cases hx : x = 0
  · subst hx
    simp
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i : ι, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])

/-- Generalized Weyl–Heisenberg shift-and-phase error operator on `Coding.QuditSpace (ZMod q) ι`. -/
noncomputable def weylOp (q : ℕ) {ι : Type*} [Fintype ι]
    (a b : ι → ZMod q) :
    Coding.QuditSpace (ZMod q) ι →ₗ[ℂ] Coding.QuditSpace (ZMod q) ι where
  toFun u := WithLp.toLp 2 fun x ↦ weylPhase q b x * u.ofLp (x - a)
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c u := by ext x; simp [mul_left_comm]

/-- Coordinate action of `weylOp q a b`. -/
theorem weylOp_apply {q : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → ZMod q) (u : Coding.QuditSpace (ZMod q) ι) (x : ι → ZMod q) :
    (weylOp q a b u).ofLp x = weylPhase q b x * u.ofLp (x - a) := by rfl

/-- The trivial Weyl–Heisenberg operator `weylOp q 0 0` is the identity. -/
theorem weylOp_zero_zero {q : ℕ} {ι : Type*} [Fintype ι] :
    weylOp q (0 : ι → ZMod q) 0 = LinearMap.id := by
  ext u x
  simp [weylOp_apply, weylPhase_zero_left]

/-- `weylOp q a b` is supported on any site set containing the nonzero coordinates of `(a, b)`. -/
theorem weylOp_isSupportedOnSites {q : ℕ} [NeZero q] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a b : ι → ZMod q) (S : Finset ι)
    (hS : ∀ i, i ∉ S → a i = 0 ∧ b i = 0) :
    Coding.IsSupportedOnSites S (weylOp q a b) := by
  rw [Coding.isSupportedOnSites_iff]
  have hsingle : ∀ x y : ι → ZMod q,
      inner ℂ (EuclideanSpace.single y (1 : ℂ)) (weylOp q a b (EuclideanSpace.single x (1 : ℂ))) =
        weylPhase q b y * (if x = y - a then (1 : ℂ) else 0) := by
    intro x y
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, weylOp_apply]
    change weylPhase q b y * (Pi.single x (1 : ℂ) : (ι → ZMod q) → ℂ) (y - a) = _
    simp [Pi.single_apply, eq_comm]
  refine ⟨?_, ?_⟩
  · intro x y ⟨i, hiS, hxy⟩
    rw [hsingle]
    have hai : a i = 0 := (hS i hiS).1
    have hne : x ≠ y - a := fun h ↦ hxy (by simpa [hai] using congr_fun h i)
    simp [hne]
  · intro x x' y y' hin hout
    rw [hsingle, hsingle]
    have hphase : weylPhase q b y = weylPhase q b y' := by
      unfold weylPhase
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · rw [(hin i hi).2]
      · rw [(hS i hi).2]; simp
    have hiff : x = y - a ↔ x' = y' - a := by
      constructor <;> intro h <;> ext i
      · by_cases hi : i ∈ S
        · simp only [Pi.sub_apply]
          rw [← (hin i hi).1, ← (hin i hi).2]
          exact congr_fun h i
        · simp [(hout i hi).2, (hS i hi).1]
      · by_cases hi : i ∈ S
        · simp only [Pi.sub_apply]
          rw [(hin i hi).1, (hin i hi).2]
          exact congr_fun h i
        · simp [(hout i hi).1, (hS i hi).1]
    rw [hphase, if_congr hiff rfl rfl]

end ZModCharacters

/-! ### 3. Two-Center Fourier Inversion in the Hamming Scheme (`eq:two-center-fourier`) -/

section TwoCenterFourier

private lemma sum_weylPhase_hammingSphere {Q n : ℕ} [NeZero Q]
    (y : Fin n → ZMod Q) (j : ℕ) :
    ∑ x ∈ TauCeti.hammingSphere (0 : Fin n → ZMod Q) j, weylPhase Q y x =
      (TauCeti.krawtchouk Q n j (hammingNorm y) : ℂ) := by
  classical
  -- Partition `hammingSphere 0 j` by support `T ∈ univ.powersetCard j`
  have hpart : TauCeti.hammingSphere (0 : Fin n → ZMod Q) j =
      (Finset.univ.powersetCard j).biUnion fun T ↦
        Fintype.piFinset fun i ↦ if i ∈ T then Finset.univ.erase (0 : ZMod Q) else {0} := by
    ext x
    simp only [TauCeti.mem_hammingSphere, hammingDist_zero_left, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hx
      refine ⟨Finset.univ.filter fun i ↦ x i ≠ 0, hx, fun i ↦ ?_⟩
      by_cases hi : x i = 0 <;> simp [hi]
    · rintro ⟨T, hTc, hx⟩
      have hsupp : (Finset.univ.filter fun i ↦ x i ≠ 0) = T := by
        ext i; specialize hx i
        by_cases hi : i ∈ T <;> simp_all
      rw [hammingNorm, hsupp, hTc]
  rw [hpart, Finset.sum_biUnion]
  · have hterm : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (∑ x ∈ Fintype.piFinset (fun i ↦ if i ∈ T then Finset.univ.erase (0 : ZMod Q) else {0}),
          weylPhase Q y x) =
        ∏ i ∈ T, if y i ≠ 0 then (-1 : ℂ) else ((Q : ℂ) - 1) := by
      intro T _
      dsimp only [weylPhase]
      set box : Fin n → Finset (ZMod Q) :=
        fun i ↦ if i ∈ T then Finset.univ.erase (0 : ZMod Q) else {0}
      have hpi : ∑ x ∈ Fintype.piFinset box, ∏ i, zetaPow Q ((y i * x i).val : ℤ) =
          ∏ i : Fin n, ∑ c ∈ box i, zetaPow Q ((y i * c).val : ℤ) := by
        have hbij : ∑ x ∈ Fintype.piFinset box, ∏ i, zetaPow Q ((y i * x i).val : ℤ) =
            ∑ x : ∀ i : Fin n, box i, ∏ i, zetaPow Q ((y i * (x i).1).val : ℤ) := by
          refine Finset.sum_bij (fun x hx i ↦ ⟨x i, Fintype.mem_piFinset.mp hx i⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun x₁ _ x₂ _ h ↦ funext fun i ↦ congrArg Subtype.val (congr_fun h i))
            (fun f _ ↦ ⟨fun i ↦ (f i).1, Fintype.mem_piFinset.mpr fun i ↦ (f i).2,
              funext fun _ ↦ Subtype.ext rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hbij, ← Fintype.prod_sum (fun i (c : box i) ↦ zetaPow Q ((y i * c.1).val : ℤ))]
        exact Finset.prod_congr rfl fun i _ ↦
          Finset.sum_coe_sort (box i) (fun c ↦ zetaPow Q ((y i * c).val : ℤ))
      rw [hpi]
      have hcoord : ∀ i : Fin n,
          (∑ c ∈ box i, zetaPow Q ((y i * c).val : ℤ)) =
          if i ∈ T then (if y i ≠ 0 then (-1 : ℂ) else (Q : ℂ) - 1) else 1 := by
        intro i
        dsimp only [box]
        split_ifs with hi hy
        · have hfull := sum_zetaPow_mul (q := Q) (y i)
          simp only [hy, ↓reduceIte] at hfull
          have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod Q)))
            (f := fun c ↦ zetaPow Q ((c * y i).val : ℤ)) (a := 0) (Finset.mem_univ 0)
          simp only [zero_mul, ZMod.val_zero, Nat.cast_zero, zetaPow_zero] at hsplit
          have hcomm : ∑ c ∈ Finset.univ.erase (0 : ZMod Q), zetaPow Q ((y i * c).val : ℤ) =
              ∑ c ∈ Finset.univ.erase (0 : ZMod Q), zetaPow Q ((c * y i).val : ℤ) :=
            Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm]
          rw [hfull] at hsplit
          rw [hcomm]
          linear_combination hsplit
        · push Not at hy
          simp [hy, zetaPow_zero, Finset.card_erase_of_mem (Finset.mem_univ _), ZMod.card,
            Nat.cast_sub (NeZero.one_le)]
        · simp [zetaPow_zero]
      simp_rw [hcoord]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [Finset.sum_congr rfl hterm]
    -- Evaluate `∑_{|T|=j} ∏_{i ∈ T} (if y i ≠ 0 then -1 else Q - 1)` by grouping on `|T ∩ supp y|`
    let S := Finset.univ.filter fun i : Fin n ↦ y i ≠ 0
    have hScard : S.card = hammingNorm y := rfl
    have hprod_val : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (∏ i ∈ T, if y i ≠ 0 then (-1 : ℂ) else ((Q : ℂ) - 1)) =
        (-1 : ℂ) ^ (T ∩ S).card * ((Q : ℂ) - 1) ^ (j - (T ∩ S).card) := by
      intro T hT
      rw [← Finset.prod_filter_mul_prod_filter_not T (fun i ↦ y i ≠ 0)]
      have h1 : T.filter (fun i ↦ y i ≠ 0) = T ∩ S := by ext i; simp [S]
      have h2 : (T.filter (fun i ↦ ¬ y i ≠ 0)).card = j - (T ∩ S).card := by
        have hadd := Finset.card_filter_add_card_filter_not (s := T) (fun i ↦ y i ≠ 0)
        rw [h1, (Finset.mem_powersetCard.mp hT).2] at hadd; omega
      have hp1 : (∏ i ∈ T.filter (fun i ↦ y i ≠ 0),
            if y i ≠ 0 then (-1 : ℂ) else ((Q : ℂ) - 1)) = (-1 : ℂ) ^ (T ∩ S).card := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ (-1 : ℂ)) fun i hi ↦ by
            simp [(Finset.mem_filter.mp hi).2],
          Finset.prod_const, h1]
      have hp2 : (∏ i ∈ T.filter (fun i ↦ ¬ y i ≠ 0),
            if y i ≠ 0 then (-1 : ℂ) else ((Q : ℂ) - 1)) = ((Q : ℂ) - 1) ^ (j - (T ∩ S).card) := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ ((Q : ℂ) - 1)) fun i hi ↦ by
            simp [(Finset.mem_filter.mp hi).2],
          Finset.prod_const, h2]
      rw [hp1, hp2]
    rw [Finset.sum_congr rfl hprod_val]
    have hpart_j : (Finset.univ : Finset (Fin n)).powersetCard j =
        (Finset.range (j + 1)).biUnion fun a ↦
          ((Finset.univ : Finset (Fin n)).powersetCard j).filter fun T ↦ (T ∩ S).card = a := by
      ext T
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hT
        refine ⟨(T ∩ S).card, ?_, hT, rfl⟩
        have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := T) (s₂ := S))
        rw [(Finset.mem_powersetCard.mp hT).2] at hle; omega
      · rintro ⟨_, _, hT, _⟩; exact hT
    rw [hpart_j, Finset.sum_biUnion]
    · rw [TauCeti.krawtchouk_def]
      push_cast
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_range] at ha
      have hconst : ∀ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter
          (fun T ↦ (T ∩ S).card = a),
          (-1 : ℂ) ^ (T ∩ S).card * ((Q : ℂ) - 1) ^ (j - (T ∩ S).card) =
          (-1 : ℂ) ^ a * ((Q : ℂ) - 1) ^ (j - a) := fun T hT ↦ by
        rw [(Finset.mem_filter.mp hT).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (((Finset.univ : Finset (Fin n)).powersetCard j).filter
          (fun T ↦ (T ∩ S).card = a)).card =
          S.card.choose a * (n - S.card).choose (j - a) := by
        have hbij : (((Finset.univ : Finset (Fin n)).powersetCard j).filter
            (fun T ↦ (T ∩ S).card = a)).card =
            (S.powersetCard a ×ˢ Sᶜ.powersetCard (j - a)).card := by
          refine Finset.card_bij (fun T _ ↦ (T ∩ S, T \ S)) (fun T hT ↦ ?_)
            (fun T₁ _ T₂ _ h ↦ ?_) (fun p hp ↦ ?_)
          · rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
            rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
            have hadd := Finset.card_sdiff_add_card_inter T S
            rw [hT.1.2, hT.2] at hadd
            refine ⟨⟨Finset.inter_subset_right, hT.2⟩,
              ⟨fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2, ?_⟩⟩
            dsimp only; omega
          · rcases Prod.mk.inj h with ⟨h1, h2⟩
            rw [← Finset.sdiff_union_inter T₁ S, ← Finset.sdiff_union_inter T₂ S, h1, h2]
          · rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
            have hdisj : Disjoint p.1 p.2 := Finset.disjoint_left.mpr fun i h1 h2 ↦
              (Finset.mem_compl.mp (hp.2.1 h2)) (hp.1.1 h1)
            have hinter : (p.1 ∪ p.2) ∩ S = p.1 := by
              ext i
              simp only [Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨h12, hS⟩ ↦
                  h12.elim id (fun h2 ↦ absurd hS (Finset.mem_compl.mp (hp.2.1 h2))),
                fun h1 ↦ ⟨Or.inl h1, hp.1.1 h1⟩⟩
            have hsdiff : (p.1 ∪ p.2) \ S = p.2 := by
              ext i
              simp only [Finset.mem_sdiff, Finset.mem_union]
              exact ⟨fun ⟨h12, hnS⟩ ↦ h12.elim (fun h1 ↦ absurd (hp.1.1 h1) hnS) id,
                fun h2 ↦ ⟨Or.inr h2, Finset.mem_compl.mp (hp.2.1 h2)⟩⟩
            refine ⟨p.1 ∪ p.2, ?_, Prod.ext hinter hsdiff⟩
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨⟨Finset.subset_univ _, by
                rw [Finset.card_union_of_disjoint hdisj, hp.1.2, hp.2.2]; omega⟩,
              by rw [hinter, hp.1.2]⟩
        rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_compl, Fintype.card_fin]
      rw [hcnt, hScard]
      push_cast
      ring
    · intro a₁ _ a₂ _ hne
      exact Finset.disjoint_left.mpr fun T h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  · intro T₁ _ T₂ _ hne
    refine Finset.disjoint_left.mpr fun x h1 h2 ↦ hne (Finset.ext fun i ↦ ?_)
    have hx1 := Fintype.mem_piFinset.mp h1 i
    have hx2 := Fintype.mem_piFinset.mp h2 i
    by_cases hi1 : i ∈ T₁ <;> by_cases hi2 : i ∈ T₂ <;> simp_all

/-- **Two-center Fourier inversion** in the $Q$-ary Hamming scheme (`eq:two-center-fourier`):
for every $Q \ge 2$, length $n$, radius $t$, and separation $s \le n$,
$Q^n c_t^{(Q)}(n, s) = \sum_{i = 0}^n L_t^{(Q, n)}(i)^2 P_i^{(Q)}(s; n)$. -/
theorem twoCenter_fourier_inversion {Q n t s : ℕ} (hQ : 2 ≤ Q) (hsn : s ≤ n) :
    (Q : ℝ) ^ n * (twoBallInter Q n t s : ℝ) =
      ∑ i ∈ Finset.range (n + 1),
        (lloydSum Q n t i) ^ 2 * (TauCeti.krawtchouk Q n i s : ℝ) := by
  classical
  have : NeZero Q := ⟨by omega⟩
  have h1ne0 : (1 : ZMod Q) ≠ 0 := by
    intro h
    have hval : (1 : ZMod Q).val = (0 : ZMod Q).val := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : Q ≠ 1)] at hval
    exact one_ne_zero hval
  -- Fix a word `w : Fin n → ZMod Q` of Hamming weight `s`
  let w : Fin n → ZMod Q := fun i ↦ if i.val < s then 1 else 0
  have hw_norm : hammingNorm w = s := by
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0) =
        Finset.univ.filter fun i : Fin n ↦ i.val < s := by
      ext i; simp [w, h1ne0]
    rw [hammingNorm, hfilt]
    have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < s).card = (Finset.range s).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ?_)
      · rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2
      · rw [Finset.mem_range] at hk; exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
    rw [hbij, Finset.card_range]
  let ball : Finset (Fin n → ZMod Q) := TauCeti.hammingBall (0 : Fin n → ZMod Q) t
  -- Step 1: Fourier transform of `1_ball` at `y` is `lloydSum Q n t (hammingNorm y)`
  have hhat : ∀ y : Fin n → ZMod Q,
      ∑ x ∈ ball, weylPhase Q y x = (lloydSum Q n t (hammingNorm y) : ℂ) := by
    intro y
    rw [show ball = (Finset.range (t + 1)).biUnion (TauCeti.hammingSphere (0 : Fin n → ZMod Q)) from
      TauCeti.hammingBall_eq_biUnion_hammingSphere 0 t]
    rw [Finset.sum_biUnion]
    · simp_rw [sum_weylPhase_hammingSphere]
      rw [lloydSum_eq_sum_krawtchouk]
      push_cast
      rfl
    · exact (TauCeti.pairwiseDisjoint_hammingSphere (0 : Fin n → ZMod Q) _).subset
        (Set.subset_univ _)
  -- Step 2: Evaluate `∑ y, (∑ x ∈ ball, weylPhase Q y x)^2 * weylPhase Q y (-w)` in two ways!
  have hway1 :
      ∑ y : Fin n → ZMod Q, (∑ x ∈ ball, weylPhase Q y x) ^ 2 * weylPhase Q y (-w) =
      ((Q : ℝ) ^ n * (twoBallInter Q n t s : ℝ) : ℂ) := by
    have hexp : ∀ y : Fin n → ZMod Q,
        (∑ x ∈ ball, weylPhase Q y x) ^ 2 * weylPhase Q y (-w) =
        ∑ x₁ ∈ ball, ∑ x₂ ∈ ball, weylPhase Q y (x₁ + x₂ - w) := fun y ↦ by
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [sub_eq_add_neg, weylPhase_add_right, weylPhase_add_right]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
    simp_rw [sum_weylPhase_left, Fintype.card_fin]
    have hcount : ∀ x₁ ∈ ball,
        (∑ x₂ ∈ ball, if x₁ + x₂ - w = 0 then (Q : ℂ) ^ n else 0) =
        if x₁ ∈ TauCeti.hammingBall w t then (Q : ℂ) ^ n else 0 := by
      intro x₁ _
      by_cases hx : x₁ ∈ TauCeti.hammingBall w t
      · simp only [hx, ↓reduceIte]
        have hwsub : w - x₁ ∈ ball := by
          rw [TauCeti.mem_hammingBall] at hx ⊢
          have heq : hammingNorm (w - x₁) = hammingDist w x₁ := by
            simp [hammingNorm, hammingDist, sub_eq_zero]
          rwa [hammingDist_zero_left, heq]
        rw [Finset.sum_eq_single (w - x₁)]
        · simp [add_sub_cancel]
        · intro x₂ _ hne
          have hne0 : x₁ + x₂ - w ≠ 0 := fun h0 ↦
            hne (by rw [sub_eq_zero] at h0; linear_combination h0)
          simp only [hne0, ↓reduceIte]
        · intro hm; exact absurd hwsub hm
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_eq_zero fun x₂ hx₂ ↦ ?_
        have hne0 : x₁ + x₂ - w ≠ 0 := by
          intro h0
          have heq : x₂ = w - x₁ := by rw [sub_eq_zero] at h0; linear_combination h0
          subst heq
          apply hx
          rw [TauCeti.mem_hammingBall] at hx₂ ⊢
          have heq' : hammingNorm (w - x₁) = hammingDist w x₁ := by
            simp [hammingNorm, hammingDist, sub_eq_zero]
          rwa [hammingDist_zero_left, heq'] at hx₂
        simp only [hne0, ↓reduceIte]
    rw [Finset.sum_congr rfl hcount, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    have hinter : (ball.filter (· ∈ TauCeti.hammingBall w t)) = ball ∩ TauCeti.hammingBall w t := by
      ext x; simp
    rw [hinter, card_inter_hammingBall_eq_twoBallInter, Fintype.card_fin, ZMod.card,
      hammingDist_zero_left, hw_norm]
    push_cast
    ring
  have hway2 :
      ∑ y : Fin n → ZMod Q, (∑ x ∈ ball, weylPhase Q y x) ^ 2 * weylPhase Q y (-w) =
      ((∑ i ∈ Finset.range (n + 1),
        (lloydSum Q n t i) ^ 2 * (TauCeti.krawtchouk Q n i s : ℝ) : ℝ) : ℂ) := by
    simp_rw [hhat]
    have hpart : (Finset.univ : Finset (Fin n → ZMod Q)) =
        (Finset.range (n + 1)).biUnion (TauCeti.hammingSphere (0 : Fin n → ZMod Q)) := by
      rw [← TauCeti.hammingBall_eq_biUnion_hammingSphere,
        TauCeti.hammingBall_eq_univ_of_le 0 (by simp)]
    rw [hpart, Finset.sum_biUnion]
    · push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconst : ∀ y ∈ TauCeti.hammingSphere (0 : Fin n → ZMod Q) i,
          (lloydSum Q n t (hammingNorm y) : ℂ) ^ 2 * weylPhase Q y (-w) =
          (lloydSum Q n t i : ℂ) ^ 2 * weylPhase Q (-w) y := fun y hy ↦ by
        rw [TauCeti.mem_hammingSphere, hammingDist_zero_left] at hy
        rw [hy, weylPhase_comm]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, sum_weylPhase_hammingSphere]
      have hneg_norm : hammingNorm (-w) = s := by
        have hneg : hammingNorm (-w) = hammingNorm w := by simp [hammingNorm]
        rw [hneg, hw_norm]
      rw [hneg_norm]
    · exact (TauCeti.pairwiseDisjoint_hammingSphere (0 : Fin n → ZMod Q) _).subset
        (Set.subset_univ _)
  exact Complex.ofReal_injective (by
    simpa [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast] using
      hway1.symm.trans hway2)

end TwoCenterFourier

end Papers.arxiv_2606_22538
