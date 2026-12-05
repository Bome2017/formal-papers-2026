module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wang, "Sparse Polynomial-Weighted
   Expansions", arXiv:2606.24972 (v4), https://arxiv.org/abs/2606.24972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24972.WindowPartition

/-!
# High-Frequency Coalescence of Exact Block-End Carry Graphs

This module formalizes Lemma 3.4 (`high_frequency_coalescence`) in `arXiv:2606.24972v4` under
standard Lean axioms: in any fixed denominator band $[D, 2D)$ and block word $B$ of span at least
$3 \ell_D$, at most one exact block-end carry graph of degree at most $d$ with clearing denominator
$\le W^s$ and interior continuation at least `interiorContReq d (logScale b N)` is realized on at
least $W^{1/2}$ distinct endpoints. It also exports `le_pow_logScale` and `den_topState_le_mul`
for downstream interior-cell and density modules.

## Main declarations

- `Papers.arxiv_2606_24972.le_pow_logScale`,
  `Papers.arxiv_2606_24972.den_topState_le_mul`.
- `Papers.arxiv_2606_24972.high_frequency_coalescence`.

## Source correspondence

- `EP260_v5.tex`, Section 3, lines 767–817 (`arXiv:2606.24972v4`),
  covering `\label{lem:coalescence}`.
-/

public section

namespace Papers.arxiv_2606_24972

open Polynomial

/-! ### Logarithmic-scale growth, walk-prefix comparability, and polynomial vanishing helpers -/

/-- Upper bound $N \le b^{\mathrm{logScale}(b, N)}$ for $b \ge 2$ and $N \ge 1$. -/
theorem le_pow_logScale {b N : ℕ} (hb : 2 ≤ b) (hN : 1 ≤ N) :
    (N : ℝ) ≤ (b : ℝ) ^ logScale b N := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hceil : Real.logb (b : ℝ) (N : ℝ) ≤ (logScale b N : ℝ) := by
    rw [logScale_def]; exact Nat.le_ceil _
  calc
    (N : ℝ) = (b : ℝ) ^ Real.logb (b : ℝ) (N : ℝ) :=
      (Real.rpow_logb (by positivity) hb_gt1.ne' hNR).symm
    _ ≤ (b : ℝ) ^ (logScale b N : ℝ) := (Real.rpow_le_rpow_left_iff hb_gt1).mpr hceil
    _ = (b : ℝ) ^ logScale b N := Real.rpow_natCast _ _

/-- If $T \cdot P \in \mathrm{Int}(\mathbb{Z})$ and $\deg P \le d$, then the reduced denominator of
`topState A d P` divides $|A| \cdot |T|$ and hence is at most `A.natAbs * T.natAbs`. -/
theorem den_topState_le_mul {A T : ℤ} {d : ℕ} {P : ℚ[X]}
    (hA : 1 ≤ A) (hT : 1 ≤ T) (hdeg : P.natDegree ≤ d)
    (hint : (T : ℚ) • P ∈ Polynomial.intValuedInt) :
    (topState A d P).den ≤ A.natAbs * T.natAbs := by
  have hsmul_deg : ((T : ℚ) • P).natDegree ≤ d := (Polynomial.natDegree_smul_le _ _).trans hdeg
  rcases (mem_intValuedInt_iff_newtonCoeff hsmul_deg).mp hint d le_rfl with ⟨c, hc⟩
  rw [newtonCoeff_smul] at hc
  set μ := topState A d P
  have hA_ne : (A : ℚ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
  have hμ_mul : μ * ((A * T : ℤ) : ℚ) = (c : ℚ) := by
    dsimp [μ]; rw [topState_def, Int.cast_mul]; field_simp [hA_ne]; linarith
  have hrat : (μ.num : ℚ) * ((A * T : ℤ) : ℚ) = (c : ℚ) * (μ.den : ℚ) := by
    calc
      (μ.num : ℚ) * ((A * T : ℤ) : ℚ)
        = (μ * (μ.den : ℚ)) * ((A * T : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (μ * ((A * T : ℤ) : ℚ)) * (μ.den : ℚ) := by ring
      _ = (c : ℚ) * (μ.den : ℚ) := by rw [hμ_mul]
  have hz : μ.num * (A * T) = c * (μ.den : ℤ) := by exact_mod_cast hrat
  have hdvdZ : (μ.den : ℤ) ∣ (A * T) * μ.num := ⟨c, by linarith⟩
  have hcopZ : IsCoprime (μ.den : ℤ) μ.num :=
    Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast]; exact μ.reduced.symm)
  have hdvdN : μ.den ∣ (A * T).natAbs := Int.ofNat_dvd_left.mp (hcopZ.dvd_of_dvd_mul_right hdvdZ)
  rw [Int.natAbs_mul] at hdvdN
  have hpos : 0 < A.natAbs * T.natAbs := Nat.mul_pos (by omega) (by omega)
  exact Nat.le_of_dvd hpos hdvdN

private theorem isInteriorWalk_prefix_or_prefix {b : ℕ} (hb : 2 ≤ b) {μ : ℚ} {w₁ w₂ : List ℕ}
    (h₁ : IsInteriorWalk b μ w₁) (h₂ : IsInteriorWalk b μ w₂) :
    w₁ <+: w₂ ∨ w₂ <+: w₁ := by
  induction w₁ generalizing μ w₂ with
  | nil => exact Or.inl List.nil_prefix
  | cons g₁ tl₁ ih =>
    cases w₂ with
    | nil => exact Or.inr List.nil_prefix
    | cons g₂ tl₂ =>
      rw [isInteriorWalk_cons_iff] at h₁ h₂
      have hg_eq : g₁ = g₂ := interior_successor_unique hb h₁.1 h₁.2.head h₂.2.head
      subst hg_eq
      rcases ih h₁.2 h₂.2 with hp | hp
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
      · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)

private theorem isInteriorWalk_prefix_of_wordSpan_le {b : ℕ} (hb : 2 ≤ b) {μ : ℚ}
    {w₁ w₂ : List ℕ} (h₁ : IsInteriorWalk b μ w₁) (h₂ : IsInteriorWalk b μ w₂)
    (hpos₁ : ∀ g ∈ w₁, 1 ≤ g) (hspan : wordSpan w₁ ≤ wordSpan w₂) :
    w₁ <+: w₂ := by
  rcases isInteriorWalk_prefix_or_prefix hb h₁ h₂ with hp | ⟨t, ht⟩
  · exact hp
  · cases t with
    | nil => rw [List.append_nil] at ht; rw [ht]
    | cons g tl =>
      have hg1 : 1 ≤ g := hpos₁ g (by rw [← ht]; simp)
      have hsum := congrArg wordSpan ht
      rw [wordSpan_append, wordSpan_cons] at hsum
      omega

private theorem eq_zero_of_natDegree_le_of_eval_add_eq_zero {P : ℚ[X]} {d base : ℕ}
    (hdeg : P.natDegree ≤ d)
    (heval : ∀ j ∈ Finset.range (d + 1), P.eval ((base + j : ℕ) : ℚ) = 0) :
    P = 0 := by
  by_contra hne
  let pts : Finset ℚ := (Finset.range (d + 1)).image (fun j : ℕ ↦ ((base + j : ℕ) : ℚ))
  have hinj : Function.Injective (fun j : ℕ ↦ ((base + j : ℕ) : ℚ)) := fun j₁ j₂ h ↦ by
    have hnat : base + j₁ = base + j₂ := Nat.cast_injective h
    omega
  have hpts_card : pts.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub : pts ⊆ P.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact heval j hj
  have hcard_le : pts.card ≤ P.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  omega

/-! ### Lemma 3.4: High-frequency coalescence of exact block-end carry graphs -/

private theorem coalescence_shifted_diff_divisible (b Q : ℕ) (w C₁ C₂ : ℚ[X]) {T₁ T₂ : ℤ}
    (hT₁ : (T₁ : ℚ) • C₁ ∈ Polynomial.intValuedInt)
    (hT₂ : (T₂ : ℚ) • C₂ ∈ Polynomial.intValuedInt) (F_word : List ℕ) (z : ℤ) :
    ∃ m : ℤ,
      (((T₁ * T₂ : ℤ) : ℚ) • (graphWalk b Q w C₁ F_word - graphWalk b Q w C₂ F_word)).eval
          (z : ℚ) =
        (b : ℚ) ^ wordSpan F_word * (m : ℚ) := by
  set F := wordSpan F_word
  have hdiff_walk :
      graphWalk b Q w C₁ F_word - graphWalk b Q w C₂ F_word =
        ((b : ℚ) ^ F) • (C₁ - C₂).comp (X - C (F : ℚ)) := by
    rw [graphWalk_eq_pow_smul_comp_sub_wordCorrectionPoly,
      graphWalk_eq_pow_smul_comp_sub_wordCorrectionPoly, Polynomial.sub_comp, smul_sub]
    abel
  have hT_diff : ((T₁ * T₂ : ℤ) : ℚ) • (C₁ - C₂) ∈ Polynomial.intValuedInt := by
    have heq : ((T₁ * T₂ : ℤ) : ℚ) • (C₁ - C₂) =
        (T₂ : ℚ) • ((T₁ : ℚ) • C₁) - (T₁ : ℚ) • ((T₂ : ℚ) • C₂) := by
      ext k
      simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_sub, smul_eq_mul,
        Int.cast_mul]
      ring
    rw [heq]
    have hsmul : ∀ (c : ℤ) {P : ℚ[X]}, P ∈ Polynomial.intValuedInt →
        (c : ℚ) • P ∈ Polynomial.intValuedInt := fun c {P} hP ↦ by
      rw [Algebra.smul_def, Polynomial.algebraMap_eq]
      exact Subalgebra.mul_mem _ (Polynomial.C_algebraMap_mem_intValued (S := ℚ) c) hP
    exact Subalgebra.sub_mem _ (hsmul T₂ hT₁) (hsmul T₁ hT₂)
  have hcomp_int : (((T₁ * T₂ : ℤ) : ℚ) • (C₁ - C₂)).comp (X - C (F : ℚ)) ∈
      Polynomial.intValuedInt :=
    Polynomial.comp_mem_intValued hT_diff
      (Subalgebra.sub_mem _ Polynomial.X_mem_intValued (by simp))
  rcases hcomp_int z with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [hdiff_walk, smul_comm, ← Polynomial.smul_comp, Polynomial.eval_smul, smul_eq_mul]
  have hm' :
      ((((T₁ * T₂ : ℤ) : ℚ) • (C₁ - C₂)).comp (X - C (F : ℚ))).eval (z : ℚ) = (m : ℚ) := by
    simpa using hm.symm
  rw [hm']

private theorem coalescence_single_sup_bound {b Q d N W : ℕ} (hb : 2 ≤ b) {w C_r : ℚ[X]}
    (hw_deg : w.natDegree ≤ d) (hCr_deg : C_r.natDegree ≤ d) {S : Set ℕ} (hS_inf : S.Infinite)
    {C_disp : ℝ} (hC_disp : 0 ≤ C_disp) (hW1 : 1 ≤ W) (hWN : W ≤ N)
    (hdisp_W : C_disp * (logScale b N : ℝ) ^ 2 ≤ (W : ℝ))
    (h2d_W : ((2 * d + 1 : ℕ) : ℝ) ≤ (W : ℝ) ^ (1 / 2 : ℝ))
    {F_word : List ℕ} (hF_pos : ∀ g ∈ F_word, 1 ≤ g)
    (hF_le : (wordSpan F_word : ℝ) ≤ interiorContReq d (logScale b N))
    (hF_N : wordSpan F_word + 1 ≤ N)
    {E_r : Finset ℕ} (hE_card : (W : ℝ) ^ (1 / 2 : ℝ) ≤ (E_r.card : ℝ))
    (hE_pts : ∀ x ∈ E_r,
      (N : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ (N + W : ℝ) + C_disp * (logScale b N : ℝ) ^ 2 ∧
      x ≤ 3 * N ∧
      carrySeq b Q w S x = Rat.cast (C_r.eval (x : ℚ)) ∧
      ∃ k_x u_x : ℕ, x = supportEnum S k_x ∧
        IsInteriorWalk b (topState (topNormFactor Q d w) d C_r) (windowWord S k_x u_x) ∧
        interiorContReq d (logScale b N) ≤ (wordSpan (windowWord S k_x u_x) : ℝ))
    (hF_walk : IsInteriorWalk b (topState (topNormFactor Q d w) d C_r) F_word) :
    let F := wordSpan F_word
    let a_lo : ℝ := ((N + F : ℕ) : ℝ)
    let b_hi : ℝ := ((N + W + F : ℕ) : ℝ) + C_disp * (logScale b N : ℝ) ^ 2
    let f_r : ℝ[X] := (graphWalk b Q w C_r F_word).map (algebraMap ℚ ℝ)
    let K_samp : ℝ :=
      ((d + 1 : ℕ) * (2 * d) ^ d : ℝ) * (carryBoundConst b Q w * (4 : ℝ) ^ d) * (3 : ℝ) ^ d
    ∀ z ∈ Set.Icc a_lo b_hi, |f_r.eval z| ≤ K_samp * (N : ℝ) ^ (3 * (d : ℝ) / 2) := by
  intro F a_lo b_hi f_r K_samp z hz
  have hab : a_lo ≤ b_hi := by
    dsimp [a_lo, b_hi]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) W, mul_nonneg hC_disp (sq_nonneg (logScale b N : ℝ))]
  let Y : ℝ := carryBoundConst b Q w * (4 : ℝ) ^ d * (N : ℝ) ^ d
  have hY_nn : 0 ≤ Y := by
    dsimp [Y]; have := one_le_carryBoundConst b Q w; positivity
  have hf_deg : f_r.natDegree ≤ d :=
    (Polynomial.natDegree_map_le).trans (natDegree_graphWalk_le b Q hw_deg hCr_deg F_word)
  let S_pts : Finset ℤ := E_r.image (fun x : ℕ ↦ ((x + F : ℕ) : ℤ))
  have hinj_shift : Function.Injective (fun x : ℕ ↦ ((x + F : ℕ) : ℤ)) := fun x₁ x₂ h ↦ by
    have hnat : x₁ + F = x₂ + F := Int.ofNat.inj h
    omega
  have hS_card_eq : S_pts.card = E_r.card := Finset.card_image_of_injective E_r hinj_shift
  have hS_card : 2 * d + 1 ≤ S_pts.card := by
    rw [hS_card_eq]; exact Nat.cast_le.mp (h2d_W.trans hE_card)
  have hsamp : ∀ y ∈ S_pts, (y : ℝ) ∈ Set.Icc a_lo b_hi ∧ |f_r.eval (y : ℝ)| ≤ Y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxE, rfl⟩
    obtain ⟨hx_lo, hx_hi, hx_3N, hx_carry, k_x, u_x, rfl, hwalk_x, hcont_x⟩ := hE_pts x hxE
    have hpref : F_word <+: windowWord S k_x u_x :=
      isInteriorWalk_prefix_of_wordSpan_le hb hF_walk hwalk_x hF_pos
        (Nat.cast_le.mp (hF_le.trans hcont_x))
    rcases hpref with ⟨tail_x, htail_x⟩
    have hlen_le : F_word.length ≤ u_x := by
      have h := congrArg List.length htail_x
      rw [List.length_append, length_windowWord] at h; omega
    have hF_eq : windowWord S k_x F_word.length = F_word := by
      rw [← take_windowWord S k_x hlen_le, ← htail_x, List.take_left]
    have heval_walk : carrySeq b Q w S (supportEnum S k_x + F) =
        Rat.cast ((graphWalk b Q w C_r F_word).eval ((supportEnum S k_x + F : ℕ) : ℚ)) := by
      simpa only [hF_eq, F] using
        carrySeq_eq_eval_graphWalk hb Q w C_r hS_inf k_x F_word.length hx_carry
    have hf_eval : f_r.eval ((((supportEnum S k_x + F : ℕ) : ℤ) : ℝ)) =
        carrySeq b Q w S (supportEnum S k_x + F) := by
      have hm := Polynomial.eval_intCast_map (algebraMap ℚ ℝ) (graphWalk b Q w C_r F_word)
        ((supportEnum S k_x + F : ℕ) : ℤ)
      simpa [f_r, heval_walk] using hm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp [a_lo]; push_cast; linarith
    · dsimp [b_hi]; push_cast; linarith
    · rw [hf_eval]
      refine (abs_carrySeq_le hb Q hw_deg S (supportEnum S k_x + F)).trans ?_
      have h4N : ((supportEnum S k_x + F + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
        exact_mod_cast (by omega : supportEnum S k_x + F + 1 ≤ 4 * N)
      have hpow4 : ((supportEnum S k_x + F + 1 : ℕ) : ℝ) ^ d ≤ (4 : ℝ) ^ d * (N : ℝ) ^ d :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) h4N d).trans_eq (mul_pow 4 (N : ℝ) d)
      have hC_pos := one_le_carryBoundConst b Q w
      dsimp [Y]
      nlinarith [mul_le_mul_of_nonneg_left hpow4 (by linarith : 0 ≤ carryBoundConst b Q w)]
  have hsup := sup_abs_eval_le_of_int_samples hab hY_nn hf_deg hS_card hsamp z hz
  have hlen_hi : b_hi - a_lo ≤ 2 * (W : ℝ) := by
    dsimp [a_lo, b_hi]; push_cast; linarith [hdisp_W]
  have hW_half_pos : 0 < (W : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hW1) _
  have hW_half_ge1 : 1 ≤ (W : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hW1) (by norm_num)
  have hS_ge_W : (W : ℝ) ^ (1 / 2 : ℝ) ≤ (S_pts.card : ℝ) := by rwa [hS_card_eq]
  have hW_sq_half : (W : ℝ) ^ (1 / 2 : ℝ) * (W : ℝ) ^ (1 / 2 : ℝ) = (W : ℝ) := by
    rw [← Real.rpow_add (by exact_mod_cast hW1 : (0 : ℝ) < (W : ℝ))]; norm_num
  have hratio : 1 + (b_hi - a_lo) / (S_pts.card : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hdiv1 : (b_hi - a_lo) / (S_pts.card : ℝ) ≤
        (2 * (W : ℝ)) / (W : ℝ) ^ (1 / 2 : ℝ) :=
      div_le_div₀ (by positivity) hlen_hi hW_half_pos hS_ge_W
    have hdiv2 : (2 * (W : ℝ)) / (W : ℝ) ^ (1 / 2 : ℝ) = 2 * (W : ℝ) ^ (1 / 2 : ℝ) :=
      (div_eq_iff hW_half_pos.ne').mpr (by rw [mul_assoc, hW_sq_half])
    have hWN_half : (W : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg W) (by exact_mod_cast hWN) (by norm_num)
    linarith
  have hpow_ratio : (1 + (b_hi - a_lo) / (S_pts.card : ℝ)) ^ d ≤
      (3 : ℝ) ^ d * (N : ℝ) ^ ((d : ℝ) / 2) := by
    have hnn : 0 ≤ 1 + (b_hi - a_lo) / (S_pts.card : ℝ) := by
      have : 0 ≤ b_hi - a_lo := sub_nonneg.mpr hab
      positivity
    calc
      (1 + (b_hi - a_lo) / (S_pts.card : ℝ)) ^ d
        ≤ (3 * (N : ℝ) ^ (1 / 2 : ℝ)) ^ d := pow_le_pow_left₀ hnn hratio d
      _ = (3 : ℝ) ^ d * ((N : ℝ) ^ (1 / 2 : ℝ)) ^ d := mul_pow _ _ _
      _ = (3 : ℝ) ^ d * (N : ℝ) ^ ((d : ℝ) / 2) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) d,
            ← Real.rpow_mul (Nat.cast_nonneg N)]
          congr 2; ring
  have hNd_eq : (N : ℝ) ^ d * (N : ℝ) ^ ((d : ℝ) / 2) = (N : ℝ) ^ (3 * (d : ℝ) / 2) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_trans hW1 hWN)
    rw [← Real.rpow_natCast (N : ℝ) d, ← Real.rpow_add hN_pos]
    congr 1; ring
  refine hsup.trans ?_
  calc
    ((d + 1 : ℕ) * (2 * d) ^ d : ℝ) * Y * (1 + (b_hi - a_lo) / (S_pts.card : ℝ)) ^ d
      ≤ ((d + 1 : ℕ) * (2 * d) ^ d : ℝ) * Y * ((3 : ℝ) ^ d * (N : ℝ) ^ ((d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hpow_ratio (by positivity)
    _ = K_samp * ((N : ℝ) ^ d * (N : ℝ) ^ ((d : ℝ) / 2)) := by dsimp [K_samp, Y]; ring
    _ = K_samp * (N : ℝ) ^ (3 * (d : ℝ) / 2) := by rw [hNd_eq]

private theorem eq_of_graphWalk_sub_eq_zero {b Q : ℕ} (hb : 2 ≤ b) {w C₁ C₂ : ℚ[X]}
    {gs : List ℕ} (h : graphWalk b Q w C₁ gs - graphWalk b Q w C₂ gs = 0) :
    C₁ = C₂ := by
  have hwalk_diff :
      graphWalk b Q w C₁ gs - graphWalk b Q w C₂ gs =
        ((b : ℚ) ^ wordSpan gs) • (C₁ - C₂).comp (X - C (wordSpan gs : ℚ)) := by
    rw [graphWalk_eq_pow_smul_comp_sub_wordCorrectionPoly,
      graphWalk_eq_pow_smul_comp_sub_wordCorrectionPoly, Polynomial.sub_comp, smul_sub]
    abel
  rw [h] at hwalk_diff
  have hbF_ne : ((b : ℚ) ^ wordSpan gs) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (by omega : b ≠ 0))
  have hcomp_zero : (C₁ - C₂).comp (X - C (wordSpan gs : ℚ)) = 0 :=
    (smul_eq_zero.mp hwalk_diff.symm).resolve_left hbF_ne
  have huncomp :
      ((C₁ - C₂).comp (X - C (wordSpan gs : ℚ))).comp (X + C (wordSpan gs : ℚ)) = C₁ - C₂ := by
    rw [Polynomial.comp_assoc]
    have hx : (X - C (wordSpan gs : ℚ) : ℚ[X]).comp (X + C (wordSpan gs : ℚ)) = X := by simp
    rw [hx, Polynomial.comp_X]
  have hsub_zero : C₁ - C₂ = 0 := by rw [← huncomp, hcomp_zero, Polynomial.zero_comp]
  exact sub_eq_zero.mp hsub_zero

private theorem cast_eval_smul_sub_eq {T : ℤ} (P₁ P₂ : ℚ[X]) (z : ℤ) :
    |(Rat.cast (((T : ℚ) • (P₁ - P₂)).eval (z : ℚ)) : ℝ)| =
      |(T : ℝ)| *
        |((P₁.map (algebraMap ℚ ℝ)).eval (z : ℝ) - (P₂.map (algebraMap ℚ ℝ)).eval (z : ℝ))| := by
  have h1 := Polynomial.eval_intCast_map (algebraMap ℚ ℝ) P₁ z
  have h2 := Polynomial.eval_intCast_map (algebraMap ℚ ℝ) P₂ z
  have heq : (Rat.cast (((T : ℚ) • (P₁ - P₂)).eval (z : ℚ)) : ℝ) =
      (T : ℝ) * ((P₁.map (algebraMap ℚ ℝ)).eval (z : ℝ) -
        (P₂.map (algebraMap ℚ ℝ)).eval (z : ℝ)) := by
    rw [Polynomial.eval_smul, Polynomial.eval_sub, smul_eq_mul, Rat.cast_mul, Rat.cast_intCast,
      Rat.cast_sub, h1, h2]
    rfl
  rw [heq, abs_mul]

/-- High-frequency coalescence of exact block-end carry graphs: for all sufficiently large $N$ and
all $N^\theta \le W \le N$, in any fixed denominator band $[D, 2D)$ and block word $B$ with
$\mathrm{wordSpan}(B) \ge 3 \ell_D$, at most one polynomial graph of degree at most $d$ with
clearing denominator $\le W^s$ and interior continuation at least `interiorContReq d (logScale b N)`
is realized on at least $W^{1/2}$ distinct support endpoints. -/
theorem high_frequency_coalescence {b Q d : ℕ} (hb : 2 ≤ b) (hQ : 1 ≤ Q)
    {w : ℚ[X]} (hw_int : w ∈ Polynomial.intValuedInt) (hw_deg : w.natDegree ≤ d)
    (hw_top : 1 ≤ newtonCoeff w d) {S : Set ℕ} (hS_inf : S.Infinite)
    {θ C_disp : ℝ} (hθ_pos : 0 < θ) (hC_disp : 0 ≤ C_disp) :
    ∃ N_coal : ℕ, ∀ N ≥ N_coal, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
      ∀ {D : ℕ}, 1 ≤ D → ∀ {B : List ℕ}, 3 * blockScale b D ≤ wordSpan B →
      ∀ {C₁ C₂ : ℚ[X]} {E₁ E₂ : Finset ℕ},
        C₁.natDegree ≤ d →
        (∃ T₁ : ℤ, 1 ≤ T₁ ∧ T₁ ≤ (W : ℤ) ^ triangularDim d ∧
          (T₁ : ℚ) • C₁ ∈ Polynomial.intValuedInt) →
        (∃ μ₁ : ℚ, D ≤ μ₁.den ∧ μ₁.den < 2 * D ∧ Nat.Coprime μ₁.den b ∧
          topState (topNormFactor Q d w) d C₁ = stateWalk b μ₁ B ∧
          IsInteriorState b (topState (topNormFactor Q d w) d C₁)) →
        (W : ℝ) ^ (1 / 2 : ℝ) ≤ (E₁.card : ℝ) →
        (∀ x ∈ E₁,
          (N : ℝ) ≤ (x : ℝ) ∧
          (x : ℝ) ≤ (N + W : ℝ) + C_disp * (logScale b N : ℝ) ^ 2 ∧
          x ≤ 3 * N ∧
          carrySeq b Q w S x = Rat.cast (C₁.eval (x : ℚ)) ∧
          ∃ k_x u_x : ℕ, x = supportEnum S k_x ∧
            IsInteriorWalk b (topState (topNormFactor Q d w) d C₁) (windowWord S k_x u_x) ∧
            interiorContReq d (logScale b N) ≤ (wordSpan (windowWord S k_x u_x) : ℝ)) →
        C₂.natDegree ≤ d →
        (∃ T₂ : ℤ, 1 ≤ T₂ ∧ T₂ ≤ (W : ℤ) ^ triangularDim d ∧
          (T₂ : ℚ) • C₂ ∈ Polynomial.intValuedInt) →
        (∃ μ₂ : ℚ, D ≤ μ₂.den ∧ μ₂.den < 2 * D ∧ Nat.Coprime μ₂.den b ∧
          topState (topNormFactor Q d w) d C₂ = stateWalk b μ₂ B ∧
          IsInteriorState b (topState (topNormFactor Q d w) d C₂)) →
        (W : ℝ) ^ (1 / 2 : ℝ) ≤ (E₂.card : ℝ) →
        (∀ x ∈ E₂,
          (N : ℝ) ≤ (x : ℝ) ∧
          (x : ℝ) ≤ (N + W : ℝ) + C_disp * (logScale b N : ℝ) ^ 2 ∧
          x ≤ 3 * N ∧
          carrySeq b Q w S x = Rat.cast (C₂.eval (x : ℚ)) ∧
          ∃ k_x u_x : ℕ, x = supportEnum S k_x ∧
            IsInteriorWalk b (topState (topNormFactor Q d w) d C₂) (windowWord S k_x u_x) ∧
            interiorContReq d (logScale b N) ≤ (wordSpan (windowWord S k_x u_x) : ℝ)) →
        C₁ = C₂ := by
  set A := topNormFactor Q d w
  obtain ⟨hA_pos, _⟩ := topNormFactor_pos_and_cast hQ hw_int hw_deg hw_top
  set s := triangularDim d
  let L_ell : ℕ := Nat.ceil ((max 0 (Real.logb (b : ℝ) (4 * (A.natAbs : ℝ))) + 2) / 2) + 1
  rcases exists_mul_logScale_pow_le_rpow hb 2 (C := C_disp) hθ_pos with ⟨N_disp, hN_disp⟩
  rcases exists_mul_logScale_pow_le_rpow hb 1
    (C := contConst d + (s : ℝ) + 3) zero_lt_one with ⟨N_F, hN_F⟩
  let K_samp : ℝ :=
    ((d + 1 : ℕ) * (2 * d) ^ d : ℝ) * (carryBoundConst b Q w * (4 : ℝ) ^ d) * (3 : ℝ) ^ d
  let N_2d : ℕ := Nat.ceil (((2 * d + 1 : ℕ) : ℝ) ^ (2 / θ)) + 1
  let N_sup : ℕ := Nat.ceil (2 * K_samp) + 1
  refine ⟨max (b ^ L_ell) (max N_disp (max N_F (max N_2d N_sup))),
    fun N hN W hW_lo hWN {D} hD {B} hB {C₁ C₂ E₁ E₂}
      hC₁_deg ⟨T₁, hT₁_pos, hT₁_le, hT₁_int⟩ ⟨μ₁, hμ₁_lo, hμ₁_hi, hμ₁_cop, hμ₁_walk, hμ₁_int⟩
      hE₁_card hE₁_pts
      hC₂_deg ⟨T₂, hT₂_pos, hT₂_le, hT₂_int⟩ ⟨μ₂, hμ₂_lo, hμ₂_hi, hμ₂_cop, hμ₂_walk, hμ₂_int⟩
      hE₂_card hE₂_pts ↦ ?_⟩
  have hL_ge : L_ell ≤ logScale b N := logScale_ge_of_pow_le hb ((le_max_left _ _).trans hN)
  have hN_d : N_disp ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_f : N_F ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_2d' : N_2d ≤ N :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_sup' : N_sup ≤ N :=
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  set L := logScale b N
  have hL1 : 1 ≤ L := le_trans (by omega : 1 ≤ L_ell) hL_ge
  have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hN1 : 1 ≤ N := by omega
  have hW1 : 1 ≤ W := by
    have : (1 : ℝ) ≤ (W : ℝ) :=
      (Real.one_le_rpow (by exact_mod_cast hN1) hθ_pos.le).trans hW_lo
    exact_mod_cast this
  have h2d_W : ((2 * d + 1 : ℕ) : ℝ) ≤ (W : ℝ) ^ (1 / 2 : ℝ) := by
    have hbase_pos : (0 : ℝ) < ((2 * d + 1 : ℕ) : ℝ) := by positivity
    have hN_ge : ((2 * d + 1 : ℕ) : ℝ) ^ (2 / θ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hN_2d')
    have hr := Real.rpow_le_rpow (by positivity) hN_ge (by positivity : 0 ≤ θ / 2)
    rw [← Real.rpow_mul hbase_pos.le, show (2 / θ) * (θ / 2) = 1 by field_simp [hθ_pos.ne'],
      Real.rpow_one] at hr
    have hW_half : (N : ℝ) ^ (θ / 2) ≤ (W : ℝ) ^ (1 / 2 : ℝ) := by
      have hrw : (N : ℝ) ^ (θ / 2) = ((N : ℝ) ^ θ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg N)]; congr 1; ring
      exact hrw ▸ Real.rpow_le_rpow (by positivity) hW_lo (by norm_num)
    exact hr.trans hW_half
  have hW_gt_d : d < W := by
    have h1 : ((d + 1 : ℕ) : ℝ) ≤ ((2 * d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h2 : (W : ℝ) ^ (1 / 2 : ℝ) ≤ (W : ℝ) := by
      have hw1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
      calc
        (W : ℝ) ^ (1 / 2 : ℝ) ≤ (W : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num)
        _ = (W : ℝ) := Real.rpow_one _
    exact_mod_cast (h1.trans (h2d_W.trans h2))
  -- Step 1: Coalescence of top-Newton endpoint state and denominator band bounds.
  obtain ⟨_, hwalk_eq⟩ := retainedBlockWord_determines_endpoints hb hD hB
    ⟨hμ₁_lo, hμ₁_hi⟩ ⟨hμ₂_lo, hμ₂_hi⟩ (hμ₁_walk ▸ hμ₁_int) (hμ₂_walk ▸ hμ₂_int)
  have htop_eq : topState A d C₂ = topState A d C₁ := by
    rw [hμ₂_walk, ← hwalk_eq, ← hμ₁_walk]
  have hq_eq : (topState A d C₁).den = μ₁.den := by
    rw [hμ₁_walk]; exact coprime_den_preserved_walk hμ₁_cop B
  have hq_cop : Nat.Coprime (topState A d C₁).den b := hq_eq ▸ hμ₁_cop
  have hq_lt_2D : (topState A d C₁).den < 2 * D := hq_eq ▸ hμ₁_hi
  have hD_le_Ws : (D : ℝ) ≤ (A.natAbs : ℝ) * (W : ℝ) ^ s := by
    have hq_le := den_topState_le_mul hA_pos hT₁_pos hC₁_deg hT₁_int
    have hT₁_nat : T₁.natAbs ≤ W ^ s := by
      have : (T₁.natAbs : ℤ) = T₁ := Int.natAbs_of_nonneg (by omega)
      exact_mod_cast (this.symm ▸ hT₁_le)
    have hD_nat : D ≤ A.natAbs * W ^ s :=
      (hμ₁_lo.trans (hq_eq ▸ hq_le)).trans (Nat.mul_le_mul_left A.natAbs hT₁_nat)
    exact_mod_cast hD_nat
  have hℓD_le : (blockScale b D : ℝ) ≤ ((s : ℝ) + 2) * (L : ℝ) - 1 := by
    have h1 := blockScale_le_mul_ceil_add hb hD hW1 hWN hD_le_Ws
    rw [← logScale_def] at h1
    have hL_ell_cast :
        ((max 0 (Real.logb (b : ℝ) (4 * (A.natAbs : ℝ))) + 2) / 2) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hL_ge)
    linarith [le_max_right 0 (Real.logb (b : ℝ) (4 * (A.natAbs : ℝ)))]
  -- Step 2: Common interior continuation word F_word of span F ∈ (Λ_cont L, interiorContReq d L].
  set contTarget : ℕ := Nat.floor (contConst d * (L : ℝ)) + 1
  have hcont_nn : 0 ≤ contConst d * (L : ℝ) := by rw [contConst_def]; positivity
  have htarget_gt : contConst d * (L : ℝ) < (contTarget : ℝ) := by
    dsimp [contTarget]; push_cast; exact Nat.lt_floor_add_one _
  have htarget_le : (contTarget : ℝ) ≤ contConst d * (L : ℝ) + 1 := by
    dsimp [contTarget]; push_cast; linarith [Nat.floor_le hcont_nn]
  have htarget_le_req : (contTarget : ℝ) ≤ interiorContReq d L := by
    rw [interiorContReq_def]; nlinarith [Nat.cast_nonneg (α := ℝ) s]
  obtain ⟨x₀, hx₀⟩ : E₁.Nonempty := Finset.card_pos.mp <| by
    have h1 : (1 : ℝ) ≤ ((2 * d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * d + 1)
    exact_mod_cast h1.trans (h2d_W.trans hE₁_card)
  obtain ⟨_, _, _, _, k₀, u₀, _, hwalk₀, hcont₀⟩ := hE₁_pts x₀ hx₀
  have htarget_rem₀ : contTarget ≤ wordSpan (windowWord S k₀ u₀) :=
    Nat.cast_le.mp (htarget_le_req.trans hcont₀)
  set F_word := (spanSplit contTarget (windowWord S k₀ u₀)).1
  set F := wordSpan F_word
  have hrem₀_pos : 1 ≤ (windowWord S k₀ u₀).length := List.length_pos_iff.mpr fun hemp ↦ by
    rw [hemp, wordSpan_nil] at htarget_rem₀; omega
  have hrem₀_gaps : ∀ g ∈ windowWord S k₀ u₀, g ≤ blockScale b D := fun g hg ↦
    le_blockScale_of_pow_lt_two_mul hb hD
      ((interior_walk_pow_mean_le_two_mul_den hb hq_cop hwalk₀ hrem₀_pos).1 g hg) hq_lt_2D
  have hF_gt : contConst d * (L : ℝ) < (F : ℝ) :=
    htarget_gt.trans_le (by exact_mod_cast le_wordSpan_spanSplit_fst htarget_rem₀)
  have hF_le : (F : ℝ) ≤ interiorContReq d L := by
    have hnat : F ≤ contTarget + blockScale b D := wordSpan_spanSplit_fst_le hrem₀_gaps
    have hcast : (F : ℝ) ≤ (contTarget : ℝ) + (blockScale b D : ℝ) := by exact_mod_cast hnat
    rw [interiorContReq_def]; linarith
  have hsplit₀ : F_word ++ (spanSplit contTarget (windowWord S k₀ u₀)).2 = windowWord S k₀ u₀ :=
    spanSplit_append contTarget (windowWord S k₀ u₀)
  have hF_pos : ∀ g ∈ F_word, 1 ≤ g := fun g hg ↦
    forall_mem_windowWord_pos hS_inf k₀ u₀ g (by rw [← hsplit₀]; exact List.mem_append_left _ hg)
  have hF_walk₁ : IsInteriorWalk b (topState A d C₁) F_word := by
    have hw := hwalk₀
    rw [← hsplit₀, isInteriorWalk_append_iff] at hw
    exact hw.1
  have hF_walk₂ : IsInteriorWalk b (topState A d C₂) F_word := by rwa [htop_eq]
  have hF_N : F + 1 ≤ N := by
    have h1 := hN_F N hN_f
    rw [pow_one, Real.rpow_one] at h1
    have h2 : ((F + 1 : ℕ) : ℝ) ≤ (contConst d + (s : ℝ) + 3) * (L : ℝ) := by
      rw [interiorContReq_def] at hF_le; push_cast; linarith
    exact_mod_cast h2.trans h1
  -- Step 3: Dense integer sampling and vanishing modulo b^F.
  have hdisp_W : C_disp * (L : ℝ) ^ 2 ≤ (W : ℝ) := (hN_disp N hN_d).trans hW_lo
  have hsup₁ := coalescence_single_sup_bound hb hw_deg hC₁_deg hS_inf hC_disp hW1 hWN hdisp_W
    h2d_W hF_pos hF_le hF_N hE₁_card hE₁_pts hF_walk₁
  have hsup₂ := coalescence_single_sup_bound hb hw_deg hC₂_deg hS_inf hC_disp hW1 hWN hdisp_W
    h2d_W hF_pos hF_le hF_N hE₂_card hE₂_pts hF_walk₂
  set C_tilde₁ := graphWalk b Q w C₁ F_word
  set C_tilde₂ := graphWalk b Q w C₂ F_word
  refine eq_of_graphWalk_sub_eq_zero hb (Q := Q) (w := w) (gs := F_word) ?_
  refine eq_zero_of_natDegree_le_of_eval_add_eq_zero (base := N + F)
    ((Polynomial.natDegree_sub_le _ _).trans (max_le
      (natDegree_graphWalk_le b Q hw_deg hC₁_deg F_word)
      (natDegree_graphWalk_le b Q hw_deg hC₂_deg F_word))) fun j hj ↦ ?_
  have hj_lt : j < d + 1 := Finset.mem_range.mp hj
  set z : ℤ := ((N + F + j : ℕ) : ℤ)
  have hz_Icc : (z : ℝ) ∈ Set.Icc (((N + F : ℕ) : ℝ))
      (((N + W + F : ℕ) : ℝ) + C_disp * (L : ℝ) ^ 2) := by
    refine ⟨?_, ?_⟩
    · dsimp [z]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    · dsimp [z]; push_cast
      have hjW : (j : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : j ≤ W)
      linarith [mul_nonneg hC_disp (sq_nonneg (L : ℝ))]
  obtain ⟨m_z, hm_z⟩ := coalescence_shifted_diff_divisible b Q w C₁ C₂ hT₁_int hT₂_int F_word z
  have hcast_eval :
      ((b : ℝ) ^ F) * |(m_z : ℝ)| =
        |((T₁ * T₂ : ℤ) : ℝ)| *
          |((C_tilde₁.map (algebraMap ℚ ℝ)).eval (z : ℝ) -
            (C_tilde₂.map (algebraMap ℚ ℝ)).eval (z : ℝ))| := by
    have hmR := congrArg (fun q : ℚ ↦ |(Rat.cast q : ℝ)|) hm_z
    have hpos_bF : (0 : ℝ) < (b : ℝ) ^ wordSpan F_word :=
      pow_pos (by exact_mod_cast (by omega : 0 < b)) _
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast, abs_mul,
      abs_of_pos hpos_bF] at hmR
    change ((b : ℝ) ^ F) * |(m_z : ℝ)| = _
    rw [← hmR]
    exact cast_eval_smul_sub_eq C_tilde₁ C_tilde₂ z
  have hT_le : |((T₁ * T₂ : ℤ) : ℝ)| ≤ (N : ℝ) ^ (2 * (s : ℝ)) := by
    have hT_pos : 0 ≤ T₁ * T₂ := mul_nonneg (by omega) (by omega)
    have hT_W : T₁ * T₂ ≤ (W : ℤ) ^ (2 * s) := by
      rw [Nat.mul_comm 2 s, pow_mul, sq]
      exact mul_le_mul hT₁_le hT₂_le (by omega) (pow_nonneg (Nat.cast_nonneg W) s)
    rw [abs_of_nonneg (by exact_mod_cast hT_pos)]
    have h1 : ((T₁ * T₂ : ℤ) : ℝ) ≤ (W : ℝ) ^ (2 * s) := by exact_mod_cast hT_W
    have h2 : (W : ℝ) ^ (2 * s) ≤ (N : ℝ) ^ (2 * s) :=
      pow_le_pow_left₀ (Nat.cast_nonneg W) (by exact_mod_cast hWN) (2 * s)
    exact (h1.trans h2).trans_eq (by rw [← Real.rpow_natCast]; push_cast; rfl)
  have hdiff_sup :
      |(C_tilde₁.map (algebraMap ℚ ℝ)).eval (z : ℝ) -
          (C_tilde₂.map (algebraMap ℚ ℝ)).eval (z : ℝ)| ≤
        2 * K_samp * (N : ℝ) ^ (3 * (d : ℝ) / 2) := by
    have htri := abs_sub ((C_tilde₁.map (algebraMap ℚ ℝ)).eval (z : ℝ))
      ((C_tilde₂.map (algebraMap ℚ ℝ)).eval (z : ℝ))
    linarith [hsup₁ (z : ℝ) hz_Icc, hsup₂ (z : ℝ) hz_Icc]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have h2K_lt : 2 * K_samp < (N : ℝ) ^ (2 : ℝ) := by
    have h1 : 2 * K_samp < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast (Nat.lt_of_add_one_le hN_sup' : Nat.ceil (2 * K_samp) < N))
    have h2 : (N : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      nlinarith
    exact lt_of_lt_of_le h1 h2
  have hlt_bF : ((b : ℝ) ^ F) * |(m_z : ℝ)| < (b : ℝ) ^ F := by
    have hK_nn : 0 ≤ K_samp := by
      dsimp [K_samp]; have := one_le_carryBoundConst b Q w; positivity
    have hprod_le :
        |((T₁ * T₂ : ℤ) : ℝ)| *
          |(C_tilde₁.map (algebraMap ℚ ℝ)).eval (z : ℝ) -
            (C_tilde₂.map (algebraMap ℚ ℝ)).eval (z : ℝ)| ≤
        (2 * K_samp) * ((N : ℝ) ^ (2 * (s : ℝ)) * (N : ℝ) ^ (3 * (d : ℝ) / 2)) := by
      calc
        _ ≤ (N : ℝ) ^ (2 * (s : ℝ)) * (2 * K_samp * (N : ℝ) ^ (3 * (d : ℝ) / 2)) :=
            mul_le_mul hT_le hdiff_sup (abs_nonneg _) (Real.rpow_nonneg hN_pos.le _)
        _ = (2 * K_samp) * ((N : ℝ) ^ (2 * (s : ℝ)) * (N : ℝ) ^ (3 * (d : ℝ) / 2)) := by ring
    have hprod_lt :
        (2 * K_samp) * ((N : ℝ) ^ (2 * (s : ℝ)) * (N : ℝ) ^ (3 * (d : ℝ) / 2)) <
          (N : ℝ) ^ contConst d := by
      have hpos_rpow : 0 < (N : ℝ) ^ (2 * (s : ℝ)) * (N : ℝ) ^ (3 * (d : ℝ) / 2) :=
        mul_pos (Real.rpow_pos_of_pos hN_pos _) (Real.rpow_pos_of_pos hN_pos _)
      refine (mul_lt_mul_of_pos_right h2K_lt hpos_rpow).trans_eq ?_
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, contConst_def]
      congr 1; ring
    have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
    have hN_bF : (N : ℝ) ^ contConst d < (b : ℝ) ^ F := by
      calc
        (N : ℝ) ^ contConst d
          ≤ ((b : ℝ) ^ L) ^ contConst d :=
            Real.rpow_le_rpow hN_pos.le (le_pow_logScale hb hN1)
              (by rw [contConst_def]; positivity)
        _ = (b : ℝ) ^ (contConst d * (L : ℝ)) := by
            rw [← Real.rpow_natCast (b : ℝ) L, ← Real.rpow_mul (by positivity), mul_comm]
        _ < (b : ℝ) ^ (F : ℝ) := (Real.rpow_lt_rpow_left_iff hb_gt1).mpr hF_gt
        _ = (b : ℝ) ^ F := Real.rpow_natCast _ _
    rw [hcast_eval]
    exact (hprod_le.trans_lt hprod_lt).trans hN_bF
  have hm_lt1 : |(m_z : ℝ)| < 1 := by
    have hbF_pos : (0 : ℝ) < (b : ℝ) ^ F := pow_pos (by exact_mod_cast (by omega : 0 < b)) F
    exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using hlt_bF) hbF_pos.le
  have hm_zero : m_z = 0 := by
    by_contra hmz
    have h1 : (1 : ℝ) ≤ |(m_z : ℝ)| := by exact_mod_cast Int.one_le_abs hmz
    linarith
  rw [hm_zero, Int.cast_zero, mul_zero, Polynomial.eval_smul, smul_eq_mul] at hm_z
  have hT_ne : (((T₁ * T₂ : ℤ) : ℚ)) ≠ 0 := by
    exact_mod_cast (mul_pos (by omega : 0 < T₁) (by omega : 0 < T₂)).ne'
  have hz_eq : (z : ℚ) = ((N + F + j : ℕ) : ℚ) := by simp [z]
  rw [← hz_eq]
  exact (mul_eq_zero.mp hm_z).resolve_left hT_ne

end Papers.arxiv_2606_24972
