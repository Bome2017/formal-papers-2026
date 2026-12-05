module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cui Wang, Ze-Hua Zhou, "Convex-cyclic and
   super convex-cyclic weighted shifts", arXiv:2610.26978, https://arxiv.org/abs/2610.26978.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26978.WeightedShiftDefs

/-!
# Invertible and One-Sided Lower-Bounded Bilateral Weighted Shifts and Their Direct Sums

This module formalizes Section 4 of Cui Wang and Ze-Hua Zhou,
*Convex-cyclic and super convex-cyclic weighted shifts* (`arXiv:2610.26978`,
`superconvex-cyclic_WZ_.tex`, lines 275–416):

1. **Intertwining operators and basis-change propagation (Lemma 4.1 and Lemma 4.2)**:
   For an invertible bilateral weighted backward shift $B$ on $\ell^p(\mathbb{Z}, \mathbb{K})$
   with inverse $S = B^{-1}$, any two canonical basis vectors $e_{n_0}, e_j$ are intertwined by a
   continuous linear operator $A = a B^p$ ($p \in \mathbb{Z}$, $a \neq 0$) commuting with $B$ and
   $S$. Consequently, convergence to $0$ of $P_{n_k}(B)(I - B)(e_{n_0})$, $S^{n_k}(e_{n_0})$,
   $(I - B) S^{n_k}(e_{n_0})$, or
   $\|P_{n_k}(B)(I - B)(e_{n_0})\| \|n_k (I - B) S^{n_k}(e_{m_0})\|$ at a single pair of basis
   indices $n_0, m_0 \in \mathbb{Z}$ propagates to all $i, j \in \mathbb{Z}$.
2. **One-sided lower-bounded and invertible bilateral weighted shifts (Theorem 4.6 & Theorem 4.3)**:
   Convex-cyclicity and super convex-cyclicity of bilateral weighted backward shifts whose weights
   are bounded below by $m > 0$ on negative indices ($w_r \ge m$ for all $r < 0$), and the
   specialization to invertible bilateral weighted shifts ($w_r \ge m$ for all $r \in \mathbb{Z}$).
3. **Weight-product shifting bounds**: uniform shifting inequalities bounding backward and inverse
   forward weight products at any index $|j| \le q$ by the $j = 0$ products under a one-sided
   negative-index lower bound $w_r \ge m > 0$ ($r < 0$).

## Formalization Notes

In `superconvex-cyclic_WZ_.tex`, Theorem 4.3(ii) (lines 315–318)
and Theorem 4.6(ii) (lines 350–352) inherit an extraneous $1/n$ factor in the first weight-product
term from equation `(3.5)` of Theorem 3.2; see `README.md#formalization-notes` and the formal
counterexample on $\ell^1(\mathbb{Z}, \mathbb{K})$ in
`Papers/arxiv_2610_26978/WeightedShiftCyclicity.lean`. This module formalizes the sharp repaired
statements with the duplicated $1/n$ factor removed.
-/

public section

namespace Papers.arxiv_2610_26978

open Filter Topology Dynamics SequenceSpace ContinuousLinearMap
open scoped ENNReal Polynomial

section IntertwiningLemmas

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma weight_ne_zero_of_pos_norm_lb {w : ℤ → 𝕜}
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) (j : ℤ) : w j ≠ 0 := by
  obtain ⟨m, hm, hmj⟩ := hpos
  intro h0; have hle := hmj j; rw [h0, norm_zero] at hle; linarith

private lemma commute_bilateralWeightedBackwardShift_symm (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) :
    let B := bilateralWeightedBackwardShift p w hbdd
    let S : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      (lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm
    Commute B S := by
  intro B S
  let e := lpBiWeightedBackwardShiftCLE p w hbdd hpos
  have hB : B = (e : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) :=
    (lpBiWeightedBackwardShiftCLE_coe_eq p w hbdd hpos).symm
  have hBS : B * S = 1 := by rw [hB]; exact ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
  have hSB : S * B = 1 := by rw [hB]; exact ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x
  change B * S = S * B; rw [hBS, hSB]

private lemma commute_apply_pow {X : Type*} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    {A T : X →L[𝕜] X} (hAT : Commute A T) (n : ℕ) (x : X) :
    A ((T ^ n) x) = (T ^ n) (A x) := by
  simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hAT.pow_right n).eq x

private lemma commute_apply_one_sub {X : Type*} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {A T : X →L[𝕜] X} (hAT : Commute A T) (x : X) :
    A ((1 - T) x) = (1 - T) (A x) := by
  have h := DFunLike.congr_fun hAT.eq x; simp only [mul_apply_eq_comp] at h
  rw [sub_apply, one_apply_eq_self, map_sub, h, sub_apply, one_apply_eq_self]

private lemma commute_apply_evalRealPoly {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] {A T : X →L[𝕜] X}
    (hAT : Commute A T) (P : ℝ[X]) (x : X) :
    A (evalRealPoly P T x) = evalRealPoly P T (A x) := by
  rw [evalRealPoly_apply_eq_sum, evalRealPoly_apply_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, commute_apply_pow hAT i x]

/-- **Intertwining operator between canonical basis vectors for an invertible bilateral weighted
shift** (proof of Lemma 4.1, `superconvex-cyclic_WZ_.tex`, lines 286–290): for any $n_0, j \in
\mathbb{Z}$, there exists a continuous linear operator $A = a B^p$ ($p \in \mathbb{Z}$, $a \neq 0$)
on $\ell^p(\mathbb{Z}, \mathbb{K})$ that maps $e_{n_0}$ to $e_j$ and commutes with both $B$ and
$S = B^{-1}$. -/
theorem exists_intertwining_clm_lpBasisVec (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (n₀ j : ℤ) :
    let B := bilateralWeightedBackwardShift p w hbdd
    let S : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      (lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm
    ∃ A : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p,
      A (lpBasisVec p n₀) = lpBasisVec p j ∧ Commute A B ∧ Commute A S := by
  intro B S
  have hw_ne : ∀ r : ℤ, w r ≠ 0 := weight_ne_zero_of_pos_norm_lb hpos
  have hBS : Commute B S := commute_bilateralWeightedBackwardShift_symm w hbdd hpos
  by_cases hj : j ≤ n₀
  · let d : ℕ := (n₀ - j).toNat
    have hd : n₀ - (d : ℤ) = j := by omega
    let c : 𝕜 := ∏ s ∈ Finset.range d, w (n₀ - (s : ℤ))
    have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hw_ne (n₀ - (s : ℤ))
    refine ⟨c⁻¹ • (B ^ d), ?_, ?_, ?_⟩
    · rw [smul_apply, bilateralWeightedBackwardShift_pow_lpBasisVec, hd, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
    · change (c⁻¹ • B ^ d) * B = B * (c⁻¹ • B ^ d)
      rw [smul_mul_assoc, mul_smul_comm, ((Commute.refl B).pow_left d).eq]
    · change (c⁻¹ • B ^ d) * S = S * (c⁻¹ • B ^ d)
      rw [smul_mul_assoc, mul_smul_comm, (hBS.pow_left d).eq]
  · let d : ℕ := (j - n₀).toNat
    have hd : n₀ + (d : ℤ) = j := by omega
    let c : 𝕜 := ∏ i ∈ Finset.range d, (w (n₀ + (i : ℤ) + 1))⁻¹
    have hc : c ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hw_ne (n₀ + (i : ℤ) + 1))
    refine ⟨c⁻¹ • (S ^ d), ?_, ?_, ?_⟩
    · rw [smul_apply]
      have hS : (S ^ d) (lpBasisVec p n₀) = c • lpBasisVec p j := by
        rw [lpBasisVec_def, lpBiWeightedBackwardShiftCLE_symm_pow_single, hd, ← smul_lpBasisVec]
      rw [hS, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · change (c⁻¹ • S ^ d) * B = B * (c⁻¹ • S ^ d)
      rw [smul_mul_assoc, mul_smul_comm, (hBS.symm.pow_left d).eq]
    · change (c⁻¹ • S ^ d) * S = S * (c⁻¹ • S ^ d)
      rw [smul_mul_assoc, mul_smul_comm, ((Commute.refl S).pow_left d).eq]

/-- **Lemma 4.1(i) along an arbitrary index sequence** (`superconvex-cyclic_WZ_.tex`, lines
280–281): for an invertible bilateral weighted shift $B$, if $P_{n_k}(B)(I - B)(e_{n_0}) \to 0$
for some $n_0 \in \mathbb{Z}$, then $P_{n_k}(B)(I - B)(e_j) \to 0$ for all $j \in \mathbb{Z}$. -/
theorem tendsto_evalRealPoly_cesaroConvexPoly_one_sub_lpBasisVec_of_exists_subseq (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (n : ℕ → ℕ)
    (h0 : ∃ n₀ : ℤ, Tendsto (fun k : ℕ ↦
      evalRealPoly (cesaroConvexPoly (n k)) (bilateralWeightedBackwardShift p w hbdd)
        ((1 - bilateralWeightedBackwardShift p w hbdd) (lpBasisVec p n₀))) atTop (nhds 0))
    (j : ℤ) :
    let B := bilateralWeightedBackwardShift p w hbdd
    Tendsto (fun k : ℕ ↦ evalRealPoly (cesaroConvexPoly (n k)) B ((1 - B) (lpBasisVec p j)))
      atTop (nhds 0) := by
  intro B; obtain ⟨n₀, hn₀⟩ := h0
  obtain ⟨A, hA_vec, hAB, _⟩ := exists_intertwining_clm_lpBasisVec (p := p) w hbdd hpos n₀ j
  have hA_lim :
      Tendsto (fun k : ℕ ↦ A (evalRealPoly (cesaroConvexPoly (n k)) B ((1 - B) (lpBasisVec p n₀))))
        atTop (nhds 0) := by
    simpa only [map_zero, Function.comp_def] using (A.continuous.tendsto 0).comp hn₀
  exact hA_lim.congr fun k ↦ by
    rw [commute_apply_evalRealPoly hAB, commute_apply_one_sub hAB, hA_vec]

/-- **Lemma 4.1(i)** (`superconvex-cyclic_WZ_.tex`, lines 280–281): full-sequence version of
`tendsto_evalRealPoly_cesaroConvexPoly_one_sub_lpBasisVec_of_exists_subseq`. -/
theorem tendsto_evalRealPoly_cesaroConvexPoly_one_sub_lpBasisVec_of_exists (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (h0 : ∃ n₀ : ℤ, Tendsto (fun n : ℕ ↦
      evalRealPoly (cesaroConvexPoly n) (bilateralWeightedBackwardShift p w hbdd)
        ((1 - bilateralWeightedBackwardShift p w hbdd) (lpBasisVec p n₀))) atTop (nhds 0))
    (j : ℤ) :
    let B := bilateralWeightedBackwardShift p w hbdd
    Tendsto (fun n : ℕ ↦ evalRealPoly (cesaroConvexPoly n) B ((1 - B) (lpBasisVec p j)))
      atTop (nhds 0) :=
  tendsto_evalRealPoly_cesaroConvexPoly_one_sub_lpBasisVec_of_exists_subseq w hbdd hpos id h0 j

/-- **Lemma 4.1(ii) along an arbitrary index sequence** (`superconvex-cyclic_WZ_.tex`, lines
282–283): for an invertible bilateral weighted shift $B$ with inverse $S = B^{-1}$, if
$S^{n_k}(e_{n_0}) \to 0$ for some $n_0 \in \mathbb{Z}$, then $S^{n_k}(e_j) \to 0$ for all
$j \in \mathbb{Z}$. -/
theorem tendsto_symm_pow_lpBasisVec_of_exists_subseq (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (n : ℕ → ℕ)
    (h0 : ∃ n₀ : ℤ, Tendsto (fun k : ℕ ↦
      (((lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm :
        lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) ^ (n k)) (lpBasisVec p n₀))
      atTop (nhds 0)) (j : ℤ) :
    let S : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      (lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm
    Tendsto (fun k : ℕ ↦ (S ^ (n k)) (lpBasisVec p j)) atTop (nhds 0) := by
  intro S; obtain ⟨n₀, hn₀⟩ := h0
  obtain ⟨A, hA_vec, _, hAS⟩ := exists_intertwining_clm_lpBasisVec (p := p) w hbdd hpos n₀ j
  have hA_lim : Tendsto (fun k : ℕ ↦ A ((S ^ (n k)) (lpBasisVec p n₀))) atTop (nhds 0) := by
    simpa only [map_zero, Function.comp_def] using (A.continuous.tendsto 0).comp hn₀
  exact hA_lim.congr fun k ↦ by rw [commute_apply_pow hAS, hA_vec]

/-- **Lemma 4.1(ii)** (`superconvex-cyclic_WZ_.tex`, lines 282–283): full-sequence version of
`tendsto_symm_pow_lpBasisVec_of_exists_subseq`. -/
theorem tendsto_symm_pow_lpBasisVec_of_exists (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (h0 : ∃ n₀ : ℤ, Tendsto (fun n : ℕ ↦
      (((lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm :
        lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) ^ n) (lpBasisVec p n₀))
      atTop (nhds 0)) (j : ℤ) :
    let S : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      (lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm
    Tendsto (fun n : ℕ ↦ (S ^ n) (lpBasisVec p j)) atTop (nhds 0) :=
  tendsto_symm_pow_lpBasisVec_of_exists_subseq w hbdd hpos id h0 j

/-- **Lemma 4.1(iii) along an arbitrary index sequence** (`superconvex-cyclic_WZ_.tex`, lines
284–285): for an invertible bilateral weighted shift $B$ with inverse $S = B^{-1}$, if
$(I - B) S^{n_k}(e_{n_0}) \to 0$ for some $n_0 \in \mathbb{Z}$, then $(I - B) S^{n_k}(e_j) \to 0$
for all $j \in \mathbb{Z}$. -/
theorem tendsto_one_sub_symm_pow_lpBasisVec_of_exists_subseq (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (n : ℕ → ℕ)
    (h0 : ∃ n₀ : ℤ, Tendsto (fun k : ℕ ↦
      (1 - bilateralWeightedBackwardShift p w hbdd)
        ((((lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm :
          lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) ^ (n k)) (lpBasisVec p n₀)))
      atTop (nhds 0)) (j : ℤ) :
    let B := bilateralWeightedBackwardShift p w hbdd
    let S : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      (lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm
    Tendsto (fun k : ℕ ↦ (1 - B) ((S ^ (n k)) (lpBasisVec p j))) atTop (nhds 0) := by
  intro B S; obtain ⟨n₀, hn₀⟩ := h0
  obtain ⟨A, hA_vec, hAB, hAS⟩ := exists_intertwining_clm_lpBasisVec (p := p) w hbdd hpos n₀ j
  have hA_lim :
      Tendsto (fun k : ℕ ↦ A ((1 - B) ((S ^ (n k)) (lpBasisVec p n₀)))) atTop (nhds 0) := by
    simpa only [map_zero, Function.comp_def] using (A.continuous.tendsto 0).comp hn₀
  exact hA_lim.congr fun k ↦ by
    rw [commute_apply_one_sub hAB, commute_apply_pow hAS, hA_vec]

/-- **Lemma 4.1(iii)** (`superconvex-cyclic_WZ_.tex`, lines 284–285): full-sequence version of
`tendsto_one_sub_symm_pow_lpBasisVec_of_exists_subseq`. -/
theorem tendsto_one_sub_symm_pow_lpBasisVec_of_exists (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (h0 : ∃ n₀ : ℤ, Tendsto (fun n : ℕ ↦
      (1 - bilateralWeightedBackwardShift p w hbdd)
        ((((lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm :
          lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) ^ n) (lpBasisVec p n₀)))
      atTop (nhds 0)) (j : ℤ) :
    let B := bilateralWeightedBackwardShift p w hbdd
    let S : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      (lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm
    Tendsto (fun n : ℕ ↦ (1 - B) ((S ^ n) (lpBasisVec p j))) atTop (nhds 0) :=
  tendsto_one_sub_symm_pow_lpBasisVec_of_exists_subseq w hbdd hpos id h0 j

/-- **Lemma 4.2 along an arbitrary index sequence** (`superconvex-cyclic_WZ_.tex`, lines 296–308):
for an invertible bilateral weighted shift $B$ with inverse $S = B^{-1}$, if
$\|P_{n_k}(B)(I - B)(e_{n_0})\| \|n_k (I - B) S^{n_k}(e_{m_0})\| \to 0$ for some
$n_0, m_0 \in \mathbb{Z}$, then $\|P_{n_k}(B)(I - B)(e_i)\| \|n_k (I - B) S^{n_k}(e_j)\| \to 0$
for all $i, j \in \mathbb{Z}$. -/
theorem tendsto_norm_evalRealPoly_mul_norm_nsmul_one_sub_symm_pow_of_exists_subseq (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (n : ℕ → ℕ)
    (h0 : ∃ n₀ m₀ : ℤ,
      let B := bilateralWeightedBackwardShift p w hbdd
      let S : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
        (lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm
      Tendsto (fun k : ℕ ↦
        ‖evalRealPoly (cesaroConvexPoly (n k)) B ((1 - B) (lpBasisVec p n₀))‖ *
          ‖((n k : ℝ) : 𝕜) • ((1 - B) ((S ^ (n k)) (lpBasisVec p m₀)))‖) atTop (nhds 0))
    (i j : ℤ) :
    let B := bilateralWeightedBackwardShift p w hbdd
    let S : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      (lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm
    Tendsto (fun k : ℕ ↦
      ‖evalRealPoly (cesaroConvexPoly (n k)) B ((1 - B) (lpBasisVec p i))‖ *
        ‖((n k : ℝ) : 𝕜) • ((1 - B) ((S ^ (n k)) (lpBasisVec p j)))‖) atTop (nhds 0) := by
  intro B S; obtain ⟨n₀, m₀, hlim⟩ := h0
  obtain ⟨A₁, hA₁_vec, hA₁B, _⟩ := exists_intertwining_clm_lpBasisVec (p := p) w hbdd hpos n₀ i
  obtain ⟨A₂, hA₂_vec, hA₂B, hA₂S⟩ := exists_intertwining_clm_lpBasisVec (p := p) w hbdd hpos m₀ j
  refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
    (by simpa only [mul_zero] using hlim.const_mul (‖A₁‖ * ‖A₂‖))
  have h1 : evalRealPoly (cesaroConvexPoly (n k)) B ((1 - B) (lpBasisVec p i)) =
      A₁ (evalRealPoly (cesaroConvexPoly (n k)) B ((1 - B) (lpBasisVec p n₀))) := by
    rw [commute_apply_evalRealPoly hA₁B, commute_apply_one_sub hA₁B, hA₁_vec]
  have h2 : ((n k : ℝ) : 𝕜) • ((1 - B) ((S ^ (n k)) (lpBasisVec p j))) =
      A₂ (((n k : ℝ) : 𝕜) • ((1 - B) ((S ^ (n k)) (lpBasisVec p m₀)))) := by
    rw [map_smul, commute_apply_one_sub hA₂B, commute_apply_pow hA₂S, hA₂_vec]
  rw [h1, h2]
  exact (mul_le_mul (A₁.le_opNorm _) (A₂.le_opNorm _) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

/-- **Lemma 4.2** (`superconvex-cyclic_WZ_.tex`, lines 296–308): full-sequence version of
`tendsto_norm_evalRealPoly_mul_norm_nsmul_one_sub_symm_pow_of_exists_subseq`. -/
theorem tendsto_norm_evalRealPoly_mul_norm_nsmul_one_sub_symm_pow_of_exists (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (h0 : ∃ n₀ m₀ : ℤ,
      let B := bilateralWeightedBackwardShift p w hbdd
      let S : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
        (lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm
      Tendsto (fun n : ℕ ↦
        ‖evalRealPoly (cesaroConvexPoly n) B ((1 - B) (lpBasisVec p n₀))‖ *
          ‖((n : ℝ) : 𝕜) • ((1 - B) ((S ^ n) (lpBasisVec p m₀)))‖) atTop (nhds 0)) (i j : ℤ) :
    let B := bilateralWeightedBackwardShift p w hbdd
    let S : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      (lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm
    Tendsto (fun n : ℕ ↦
      ‖evalRealPoly (cesaroConvexPoly n) B ((1 - B) (lpBasisVec p i))‖ *
        ‖((n : ℝ) : 𝕜) • ((1 - B) ((S ^ n) (lpBasisVec p j)))‖) atTop (nhds 0) :=
  tendsto_norm_evalRealPoly_mul_norm_nsmul_one_sub_symm_pow_of_exists_subseq w hbdd hpos id h0 i j

end IntertwiningLemmas

section OneSidedLowerBoundShifting

private noncomputable def bwdWeightProd (w : ℤ → ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  ∏ s ∈ Finset.range n, w (j - (s : ℤ))

private noncomputable def fwdWeightProdInv (w : ℤ → ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹

private lemma bwdWeightProd_pos {w : ℤ → ℝ} (hw_pos : ∀ r : ℤ, 0 < w r) (n : ℕ) (j : ℤ) :
    0 < bwdWeightProd w n j := Finset.prod_pos fun s _ ↦ hw_pos (j - (s : ℤ))

private lemma fwdWeightProdInv_pos {w : ℤ → ℝ} (hw_pos : ∀ r : ℤ, 0 < w r) (n : ℕ) (j : ℤ) :
    0 < fwdWeightProdInv w n j := inv_pos.mpr (Finset.prod_pos fun s _ ↦ hw_pos (j + (s : ℤ) + 1))

private lemma bwdWeightProd_succ_left (w : ℤ → ℝ) (n : ℕ) (j : ℤ) :
    bwdWeightProd w (n + 1) j = bwdWeightProd w n j * w (j - (n : ℤ)) :=
  Finset.prod_range_succ (fun s : ℕ ↦ w (j - (s : ℤ))) n

private lemma bwdWeightProd_succ_both (w : ℤ → ℝ) (n : ℕ) (j : ℤ) :
    bwdWeightProd w (n + 1) (j + 1) = w (j + 1) * bwdWeightProd w n j := by
  dsimp only [bwdWeightProd]
  rw [Finset.prod_range_succ' (fun s : ℕ ↦ w (j + 1 - (s : ℤ))) n, Nat.cast_zero, sub_zero,
    mul_comm]
  exact congrArg (w (j + 1) * ·) (Finset.prod_congr rfl fun s _ ↦ by congr 1; push_cast; ring)

private lemma fwdWeightProdInv_eq_mul_succ_left {w : ℤ → ℝ} (hw_pos : ∀ r : ℤ, 0 < w r) (n : ℕ)
    (j : ℤ) :
    fwdWeightProdInv w n j = w (j + (n : ℤ) + 1) * fwdWeightProdInv w (n + 1) j := by
  dsimp only [fwdWeightProdInv]
  rw [Finset.prod_range_succ (fun s : ℕ ↦ w (j + (s : ℤ) + 1)) n, mul_inv,
    mul_comm (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹, mul_inv_cancel_left₀ (hw_pos _).ne']

private lemma fwdWeightProdInv_succ_left_eq_succ_right (w : ℤ → ℝ) (n : ℕ) (j : ℤ) :
    fwdWeightProdInv w (n + 1) j = (w (j + 1))⁻¹ * fwdWeightProdInv w n (j + 1) := by
  dsimp only [fwdWeightProdInv]
  rw [Finset.prod_range_succ' (fun s : ℕ ↦ w (j + (s : ℤ) + 1)) n, Nat.cast_zero, add_zero,
    mul_inv, mul_comm]
  exact congrArg ((w (j + 1))⁻¹ * ·)
    (congrArg Inv.inv (Finset.prod_congr rfl fun _ _ ↦ by congr 1; push_cast; ring))

private lemma fwdWeightProdInv_succ_right_eq_mul_succ_left {w : ℤ → ℝ} (hw_pos : ∀ r : ℤ, 0 < w r)
    (n : ℕ) (j : ℤ) :
    fwdWeightProdInv w n (j + 1) = w (j + 1) * fwdWeightProdInv w (n + 1) j := by
  rw [fwdWeightProdInv_succ_left_eq_succ_right, mul_inv_cancel_left₀ (hw_pos (j + 1)).ne']

private lemma bwdWeightProd_zero_le_add {w : ℤ → ℝ} (hw_pos : ∀ r : ℤ, 0 < w r) {m : ℝ}
    (hm_pos : 0 < m) (hm : ∀ r : ℤ, r ≤ 0 → m ≤ w r) (n k : ℕ) :
    bwdWeightProd w n 0 ≤ (m⁻¹) ^ k * bwdWeightProd w (n + k) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmk : m ≤ w (0 - ((n + k : ℕ) : ℤ)) := by
      simpa only [zero_sub] using hm (-((n + k : ℕ) : ℤ)) (by omega)
    have hstep : bwdWeightProd w (n + k) 0 ≤ m⁻¹ * bwdWeightProd w (n + k + 1) 0 := by
      rw [bwdWeightProd_succ_left]
      exact (le_inv_mul_iff₀ hm_pos).mpr
        (by rw [mul_comm m]; exact mul_le_mul_of_nonneg_left hmk (bwdWeightProd_pos hw_pos _ _).le)
    exact (ih.trans (mul_le_mul_of_nonneg_left hstep (by positivity))).trans_eq
      (by rw [pow_succ, ← add_assoc, mul_assoc])

private lemma bwdWeightProd_add_both_le {w : ℤ → ℝ} (hw_pos : ∀ r : ℤ, 0 < w r) {M : ℝ}
    (hM_pos : 0 ≤ M) (hM : ∀ r : ℤ, w r ≤ M) (n d : ℕ) (j : ℤ) :
    bwdWeightProd w (n + d) (j + (d : ℤ)) ≤ M ^ d * bwdWeightProd w n j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : j + ((d + 1 : ℕ) : ℤ) = (j + (d : ℤ)) + 1 := by push_cast; ring
    rw [← add_assoc, h1, bwdWeightProd_succ_both, pow_succ', mul_assoc]
    exact mul_le_mul (hM _) ih (bwdWeightProd_pos hw_pos _ _).le hM_pos

private lemma bwdWeightProd_neg_nat_le {w : ℤ → ℝ} (hw_pos : ∀ r : ℤ, 0 < w r) {m : ℝ}
    (hm_pos : 0 < m) (hm : ∀ r : ℤ, r ≤ 0 → m ≤ w r) (n d : ℕ) :
    bwdWeightProd w n (-(d : ℤ)) ≤ (m⁻¹) ^ d * bwdWeightProd w (n + d) 0 := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    have h1 : (-(d : ℤ)) = (-((d + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
    have heq := bwdWeightProd_succ_both w n (-((d + 1 : ℕ) : ℤ)); rw [← h1] at heq
    have hstep : bwdWeightProd w n (-((d + 1 : ℕ) : ℤ)) ≤
        m⁻¹ * bwdWeightProd w (n + 1) (-(d : ℤ)) := by
      rw [heq]
      exact (le_inv_mul_iff₀ hm_pos).mpr
        (mul_le_mul_of_nonneg_right (hm _ (by omega)) (bwdWeightProd_pos hw_pos _ _).le)
    have hadd : n + 1 + d = n + (d + 1) := by omega
    exact (hstep.trans (mul_le_mul_of_nonneg_left (ih (n + 1)) (by positivity))).trans_eq
      (by rw [pow_succ', mul_assoc, hadd])

private lemma fwdWeightProdInv_le_add_left {w : ℤ → ℝ} (hw_pos : ∀ r : ℤ, 0 < w r) {M : ℝ}
    (hM_pos : 0 ≤ M) (hM : ∀ r : ℤ, w r ≤ M) (n k : ℕ) (j : ℤ) :
    fwdWeightProdInv w n j ≤ M ^ k * fwdWeightProdInv w (n + k) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : fwdWeightProdInv w (n + k) j ≤ M * fwdWeightProdInv w (n + k + 1) j := by
      rw [fwdWeightProdInv_eq_mul_succ_left hw_pos (n + k) j]
      exact mul_le_mul_of_nonneg_right (hM _) (fwdWeightProdInv_pos hw_pos _ _).le
    exact (ih.trans (mul_le_mul_of_nonneg_left hstep (by positivity))).trans_eq
      (by rw [pow_succ, ← add_assoc, mul_assoc])

private lemma fwdWeightProdInv_add_right_le {w : ℤ → ℝ} (hw_pos : ∀ r : ℤ, 0 < w r) {M : ℝ}
    (hM_pos : 0 ≤ M) (hM : ∀ r : ℤ, w r ≤ M) (n d : ℕ) (j : ℤ) :
    fwdWeightProdInv w n (j + (d : ℤ)) ≤ M ^ d * fwdWeightProdInv w (n + d) j := by
  induction d generalizing n j with
  | zero => simp
  | succ d ih =>
    have hstep : fwdWeightProdInv w (n + d) (j + 1) ≤ M * fwdWeightProdInv w (n + d + 1) j := by
      rw [fwdWeightProdInv_succ_right_eq_mul_succ_left hw_pos (n + d) j]
      exact mul_le_mul_of_nonneg_right (hM (j + 1)) (fwdWeightProdInv_pos hw_pos _ _).le
    have h1 : j + ((d + 1 : ℕ) : ℤ) = (j + 1) + (d : ℤ) := by push_cast; ring
    rw [h1]
    exact ((ih n (j + 1)).trans (mul_le_mul_of_nonneg_left hstep (by positivity))).trans_eq
      (by rw [pow_succ, ← add_assoc, mul_assoc])

private lemma fwdWeightProdInv_sub_right_le {w : ℤ → ℝ} (hw_pos : ∀ r : ℤ, 0 < w r) {m : ℝ}
    (hm_pos : 0 < m) (hm : ∀ r : ℤ, r ≤ 0 → m ≤ w r) (n d : ℕ) :
    fwdWeightProdInv w (n + d) (-1 - (d : ℤ)) ≤ (m⁻¹) ^ d * fwdWeightProdInv w n (-1) := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    have h1 : n + (d + 1) = (n + d) + 1 := by omega
    have h2 : -1 - ((d + 1 : ℕ) : ℤ) + 1 = -1 - (d : ℤ) := by push_cast; ring
    rw [h1, fwdWeightProdInv_succ_left_eq_succ_right, h2, pow_succ', mul_assoc]
    exact mul_le_mul (inv_anti₀ hm_pos (hm _ (by omega))) (ih n)
      (fwdWeightProdInv_pos hw_pos _ _).le (by positivity)

private lemma bwdWeightProd_zero_eq (w : ℤ → ℝ) (N : ℕ) :
    bwdWeightProd w (N + 1) 0 = ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ)) :=
  Finset.prod_congr rfl fun _ _ ↦ by rw [zero_sub]

private lemma fwdWeightProdInv_neg_one_eq (w : ℤ → ℝ) (N : ℕ) :
    fwdWeightProdInv w (N + 1) (-1) = (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹ :=
  congrArg Inv.inv (Finset.prod_congr rfl fun _ _ ↦ by congr 1; ring)

/-- Uniform shifting inequalities for a positive bounded weight sequence $w : \mathbb{Z} \to
\mathbb{R}$ bounded below by $m > 0$ on negative indices: for every $q \in \mathbb{N}$ there exists
$C \ge 1$ such that for all $N \ge 2 q + 1$ and all $|j| \le q$, both
$\prod_{s=0}^{N-q-1} w_{j-s} \le C \prod_{s=0}^N w_{-s}$ and
$(\prod_{s=0}^{N-q-1} w_{j+s+1})^{-1} \le C (\prod_{s=0}^N w_s)^{-1}$. -/
theorem bwdWeightProd_and_fwdWeightProdInv_shift_le {w : ℤ → ℝ}
    (hw_pos : ∀ r : ℤ, 0 < w r) (hM_ex : ∃ M : ℝ, ∀ r : ℤ, w r ≤ M)
    (hm_ex : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ w r) (q : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 2 * q + 1 ≤ N → ∀ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
      (∏ s ∈ Finset.range (N - q), w (j - (s : ℤ))) ≤
        C * (∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) ∧
      (∏ s ∈ Finset.range (N - q), w (j + (s : ℤ) + 1))⁻¹ ≤
        C * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹ := by
  obtain ⟨M₀, hM₀⟩ := hM_ex; obtain ⟨m₀, hm₀_pos, hm₀⟩ := hm_ex
  let M : ℝ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right M₀ 1
  have hM_nonneg : 0 ≤ M := zero_le_one.trans hM1
  have hM : ∀ r : ℤ, w r ≤ M := fun r ↦ (hM₀ r).trans (le_max_left M₀ 1)
  let m : ℝ := min (min m₀ (w 0)) 1
  have hm_pos : 0 < m := lt_min (lt_min hm₀_pos (hw_pos 0)) zero_lt_one
  have hm_inv_ge_one : 1 ≤ m⁻¹ := (one_le_inv₀ hm_pos).mpr (min_le_right _ 1)
  have hm : ∀ r : ℤ, r ≤ 0 → m ≤ w r := fun r hr ↦ by
    rcases lt_or_eq_of_le hr with hlt | rfl
    · exact (min_le_left _ 1).trans ((min_le_left m₀ (w 0)).trans (hm₀ r hlt))
    · exact (min_le_left _ 1).trans (min_le_right m₀ (w 0))
  let C : ℝ := M ^ (2 * q + 1) * (m⁻¹) ^ (2 * q + 1)
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ hm_inv_ge_one)
  refine ⟨C, hC1, fun N hN j hj ↦ ?_⟩
  rw [Finset.mem_Icc] at hj; let n : ℕ := N - q
  change bwdWeightProd w n j ≤ C * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ)) ∧
    fwdWeightProdInv w n j ≤ C * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹
  rw [← bwdWeightProd_zero_eq, ← fwdWeightProdInv_neg_one_eq]; refine ⟨?_, ?_⟩
  · by_cases hj0 : 0 ≤ j
    · let d : ℕ := j.toNat
      have hd_eq : (d : ℤ) = j := Int.toNat_of_nonneg hj0
      have hnd : (n - d) + d = n := by omega
      have hnd_add : (n - d) + (q + d + 1) = N + 1 := by omega
      have h1 := bwdWeightProd_add_both_le hw_pos hM_nonneg hM (n - d) d 0
      rw [hnd, zero_add, hd_eq] at h1
      have h2 := bwdWeightProd_zero_le_add hw_pos hm_pos hm (n - d) (q + d + 1)
      rw [hnd_add] at h2
      have h12 : bwdWeightProd w n j ≤ (M ^ d * (m⁻¹) ^ (q + d + 1)) * bwdWeightProd w (N + 1) 0 :=
        by simpa only [mul_assoc] using h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      exact h12.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_right₀ hM1 (by omega)) (pow_le_pow_right₀ hm_inv_ge_one (by omega))
          (by positivity) (by positivity)) (bwdWeightProd_pos hw_pos _ _).le)
    · let d : ℕ := (-j).toNat
      have hd_eq : -(d : ℤ) = j := by omega
      have hnd_add : (n + d) + (q + 1 - d) = N + 1 := by omega
      have h1 : bwdWeightProd w n j ≤ (m⁻¹) ^ d * bwdWeightProd w (n + d) 0 := by
        rw [← hd_eq]; exact bwdWeightProd_neg_nat_le hw_pos hm_pos hm n d
      have h2 := bwdWeightProd_zero_le_add hw_pos hm_pos hm (n + d) (q + 1 - d)
      rw [hnd_add] at h2
      have hpow2 : (m⁻¹) ^ d * (m⁻¹) ^ (q + 1 - d) ≤ (m⁻¹) ^ (2 * q + 1) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hm_inv_ge_one (by omega)
      have h12 : bwdWeightProd w n j ≤
          (1 * ((m⁻¹) ^ d * (m⁻¹) ^ (q + 1 - d))) * bwdWeightProd w (N + 1) 0 := by
        simpa only [one_mul, mul_assoc] using
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      exact h12.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (one_le_pow₀ hM1) hpow2 (by positivity) (by positivity))
        (bwdWeightProd_pos hw_pos _ _).le)
  · by_cases hj1 : -1 ≤ j
    · let d : ℕ := (j + 1).toNat
      have hd_eq : -1 + (d : ℤ) = j := by omega
      have hnd_add : (n + d) + (q + 1 - d) = N + 1 := by omega
      have h1 : fwdWeightProdInv w n j ≤ M ^ d * fwdWeightProdInv w (n + d) (-1) := by
        rw [← hd_eq]; exact fwdWeightProdInv_add_right_le hw_pos hM_nonneg hM n d (-1)
      have h2 := fwdWeightProdInv_le_add_left hw_pos hM_nonneg hM (n + d) (q + 1 - d) (-1)
      rw [hnd_add] at h2
      have hpow1 : M ^ d * M ^ (q + 1 - d) ≤ M ^ (2 * q + 1) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hM1 (by omega)
      have h12 : fwdWeightProdInv w n j ≤
          ((M ^ d * M ^ (q + 1 - d)) * 1) * fwdWeightProdInv w (N + 1) (-1) := by
        simpa only [mul_one, mul_assoc] using
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      exact h12.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hpow1 (one_le_pow₀ hm_inv_ge_one) zero_le_one (by positivity))
        (fwdWeightProdInv_pos hw_pos _ _).le)
    · let d : ℕ := (-1 - j).toNat
      have hd_eq : -1 - (d : ℤ) = j := by omega
      have hnd_add : n + (q + 1 + d) = (N + 1) + d := by omega
      have h1 := fwdWeightProdInv_le_add_left hw_pos hM_nonneg hM n (q + 1 + d) j
      rw [hnd_add] at h1
      have h2 : fwdWeightProdInv w ((N + 1) + d) j ≤
          (m⁻¹) ^ d * fwdWeightProdInv w (N + 1) (-1) := by
        rw [← hd_eq]; exact fwdWeightProdInv_sub_right_le hw_pos hm_pos hm (N + 1) d
      have h12 : fwdWeightProdInv w n j ≤
          (M ^ (q + 1 + d) * (m⁻¹) ^ d) * fwdWeightProdInv w (N + 1) (-1) := by
        simpa only [mul_assoc] using h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      exact h12.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_right₀ hM1 (by omega)) (pow_le_pow_right₀ hm_inv_ge_one (by omega))
          (by positivity) (by positivity)) (fwdWeightProdInv_pos hw_pos _ _).le)

private lemma inv_natCast_le_two_mul_inv {n N : ℕ} (hn : 1 ≤ n) (hN1 : 1 ≤ N) (hN : N ≤ 2 * n) :
    ((n : ℝ))⁻¹ ≤ 2 * ((N : ℝ))⁻¹ := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hle : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hN
  rw [inv_le_iff_one_le_mul₀ hn_pos, ← inv_mul_cancel₀ hN_pos.ne']
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

end OneSidedLowerBoundShifting

section Theorem46And43

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma real_weight_upper_bound_of_norm_bdd {w : ℤ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M) : ∃ M : ℝ, ∀ m : ℤ, w m ≤ M := by
  obtain ⟨M, hM⟩ := hbdd
  exact ⟨M, fun m ↦ (le_abs_self (w m)).trans (by simpa only [RCLike.norm_ofReal] using hM m)⟩

private lemma norm_ofReal_eq_of_pos {w : ℤ → ℝ} (hw_pos : ∀ m : ℤ, 0 < w m) (m : ℤ) :
    ‖((w m : ℝ) : 𝕜)‖ = w m := by rw [RCLike.norm_ofReal, abs_of_pos (hw_pos m)]

private lemma fwd_prod_inv_nonneg {w : ℤ → ℝ} (hw_pos : ∀ m : ℤ, 0 < w m) (n : ℕ) (j : ℤ) :
    0 ≤ (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹ :=
  inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le)

/-- **Theorem 4.6(i) (Convex-Cyclicity Criterion under one-sided negative-weight lower bound)**
(`superconvex-cyclic_WZ_.tex`, lines 345–349 and 354–389): let $B$ be a bilateral weighted backward
shift on $\ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$) with positive weight sequence
$(w_n)_{n \in \mathbb{Z}}$ such that $w_n \ge m > 0$ for all $n < 0$. If for every $\varepsilon > 0$
there exist arbitrarily large $N \in \mathbb{N}$ such that
$\max\{N^{-1}\prod_{s=0}^N w_{-s}, N(\prod_{s=0}^N w_s)^{-1}\} < \varepsilon$,
then $B$ satisfies `ConvexCyclicityCriterion B`. -/
theorem convexCyclicityCriterion_bilateralWeightedBackwardShift_of_neg_lower_bound (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hneg_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ w r)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      max (((N : ℝ))⁻¹ * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ)))
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) < ε) :
    ConvexCyclicityCriterion (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  have hM_ex := real_weight_upper_bound_of_norm_bdd hbdd
  have hw_ne : ∀ m : ℤ, ((w m : ℝ) : 𝕜) ≠ 0 := fun m ↦ RCLike.ofReal_ne_zero.mpr (hw_pos m).ne'
  have hex (k : ℕ) :
      ∃ n : ℕ, k + 1 ≤ n ∧ ∀ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        ((n : ℝ))⁻¹ * (∏ s ∈ Finset.range n, w (j - (s : ℤ))) < (k + 1 : ℝ)⁻¹ ∧
        (n : ℝ) * (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹ < (k + 1 : ℝ)⁻¹ := by
    obtain ⟨C, hC1, hC⟩ := bwdWeightProd_and_fwdWeightProdInv_shift_le hw_pos hM_ex hneg_lb k
    let δ : ℝ := (k + 1 : ℝ)⁻¹ / (2 * C)
    obtain ⟨N, hN_ge, hN_lt⟩ := Filter.frequently_atTop.mp (hfreq δ (by positivity)) (2 * k + 1)
    rw [max_lt_iff] at hN_lt; let n : ℕ := N - k
    have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show n ≤ N by omega)
    have hinv_le : ((n : ℝ))⁻¹ ≤ 2 * ((N : ℝ))⁻¹ :=
      inv_natCast_le_two_mul_inv (by omega) (by omega) (by omega)
    refine ⟨n, by omega, fun j hj ↦ ?_⟩
    obtain ⟨hbwd_le, hfwd_le⟩ := hC N hN_ge j hj
    have h2C_δ : 2 * C * δ = (k + 1 : ℝ)⁻¹ := mul_div_cancel₀ _ (by positivity)
    refine ⟨?_, ?_⟩
    · have h1 := (mul_le_mul hinv_le hbwd_le
        (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le) (by positivity)).trans_eq
        (show (2 * ((N : ℝ))⁻¹) * (C * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) =
          (2 * C) * (((N : ℝ))⁻¹ * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) by ring)
      exact (h1.trans_lt (mul_lt_mul_of_pos_left hN_lt.1 (by positivity))).trans_eq h2C_δ
    · have h1 := (mul_le_mul hn_le_N hfwd_le (fwd_prod_inv_nonneg hw_pos _ _)
        (by positivity)).trans_eq
        (show (N : ℝ) * (C * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) =
          C * ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) by ring)
      have h2 := h1.trans (mul_le_mul_of_nonneg_right (show C ≤ 2 * C by linarith)
        (mul_nonneg (by positivity) (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le))))
      exact (h2.trans_lt (mul_lt_mul_of_pos_left hN_lt.2 (by positivity))).trans_eq h2C_δ
  let n : ℕ → ℕ := fun k ↦ Classical.choose (hex k)
  have hn_spec (k : ℕ) := Classical.choose_spec (hex k)
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (hn_spec k).1) tendsto_id
  have hinv_k : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine convexCyclicityCriterion_bilateralWeightedBackwardShift_of_subseq hp
    (fun m : ℤ ↦ (w m : 𝕜)) hw_ne hbdd hn_top (fun j ↦ ?_) (fun j ↦ ?_)
  · simp_rw [norm_ofReal_eq_of_pos hw_pos]
    refine squeeze_zero' (Eventually.of_forall fun k ↦
      mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le))
      ((eventually_ge_atTop j.natAbs).mono fun k hk ↦ ?_) hinv_k
    exact ((hn_spec k).2 j (Finset.mem_Icc.mpr (by omega))).1.le
  · simp_rw [norm_ofReal_eq_of_pos hw_pos]
    refine squeeze_zero' (Eventually.of_forall fun k ↦
      mul_nonneg (by positivity) (fwd_prod_inv_nonneg hw_pos _ _))
      ((eventually_ge_atTop j.natAbs).mono fun k hk ↦ ?_) hinv_k
    exact ((hn_spec k).2 j (Finset.mem_Icc.mpr (by omega))).2.le

/-- **Theorem 4.6(i)** (`superconvex-cyclic_WZ_.tex`, lines 345–349): under the hypotheses of
`convexCyclicityCriterion_bilateralWeightedBackwardShift_of_neg_lower_bound`, the bilateral weighted
backward shift $B$ is convex-cyclic. -/
theorem isConvexCyclic_bilateralWeightedBackwardShift_of_neg_lower_bound (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hneg_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ w r)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      max (((N : ℝ))⁻¹ * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ)))
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) < ε) :
    IsConvexCyclic (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := secondCountableTopology_lp_int hp
  exact isConvexCyclic_of_convexCyclicityCriterion
    (convexCyclicityCriterion_bilateralWeightedBackwardShift_of_neg_lower_bound hp w hw_pos hbdd
      hneg_lb hfreq)

/-- **Theorem 4.6(i) (`Filter.liminf` formulation)** (`superconvex-cyclic_WZ_.tex`, lines 345–349):
if $w_n \ge m > 0$ for all $n < 0$ and
$\liminf_{N \to \infty} \max\{N^{-1}\prod_{s=0}^N w_{-s}, N(\prod_{s=0}^N w_s)^{-1}\} = 0$, then
$B$ is convex-cyclic. -/
theorem isConvexCyclic_bilateralWeightedBackwardShift_of_neg_lower_bound_liminf (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hneg_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ w r)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ ↦ max (((N : ℝ))⁻¹ * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ)))
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)))
    (hliminf : Filter.liminf
      (fun N : ℕ ↦ max (((N : ℝ))⁻¹ * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ)))
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)) atTop = 0) :
    IsConvexCyclic (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) :=
  isConvexCyclic_bilateralWeightedBackwardShift_of_neg_lower_bound hp w hw_pos hbdd hneg_lb
    fun _ hε ↦ Filter.frequently_lt_of_liminf_lt hcob (by linarith)

/-- **Theorem 4.6(ii) (Repaired Super Convex-Cyclicity Criterion under one-sided negative-weight
lower bound)** (`superconvex-cyclic_WZ_.tex`, lines 350–353 and 390–416): let $B$ be a bilateral
weighted backward shift on $\ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$) with positive
weight sequence $(w_n)_{n \in \mathbb{Z}}$ such that $w_n \ge m > 0$ for all $n < 0$. If for every
$\varepsilon > 0$ there exist arbitrarily large $N \in \mathbb{N}$ such that
$\max\{(\prod_{s=0}^N w_{-s})(\prod_{s=0}^N w_s)^{-1}, N(\prod_{s=0}^N w_s)^{-1}\} < \varepsilon$,
then $B$ satisfies `SuperConvexCyclicityCriterion B`. -/
theorem superConvexCyclicityCriterion_bilateralWeightedBackwardShift_of_neg_lower_bound
    (hp : p ≠ ⊤) (w : ℤ → ℝ) (hw_pos : ∀ m : ℤ, 0 < w m)
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hneg_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ w r)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      max ((∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) < ε) :
    SuperConvexCyclicityCriterion
      (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  have hM_ex := real_weight_upper_bound_of_norm_bdd hbdd
  have hw_ne : ∀ m : ℤ, ((w m : ℝ) : 𝕜) ≠ 0 := fun m ↦ RCLike.ofReal_ne_zero.mpr (hw_pos m).ne'
  have hex (k : ℕ) :
      ∃ n : ℕ, k + 1 ≤ n ∧
        (∀ h ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ∀ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          (∏ s ∈ Finset.range n, w (h - (s : ℤ))) *
            (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹ < (k + 1 : ℝ)⁻¹) ∧
        (∀ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          (n : ℝ) * (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹ < (k + 1 : ℝ)⁻¹) := by
    obtain ⟨C, hC1, hC⟩ := bwdWeightProd_and_fwdWeightProdInv_shift_le hw_pos hM_ex hneg_lb k
    let δ : ℝ := (k + 1 : ℝ)⁻¹ / (C * C)
    obtain ⟨N, hN_ge, hN_lt⟩ := Filter.frequently_atTop.mp (hfreq δ (by positivity)) (2 * k + 1)
    rw [max_lt_iff] at hN_lt; let n : ℕ := N - k
    have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show n ≤ N by omega)
    have hCC_δ : C * C * δ = (k + 1 : ℝ)⁻¹ := mul_div_cancel₀ _ (by positivity)
    have hC_le_CC : C ≤ C * C := le_mul_of_one_le_right (by positivity) hC1
    refine ⟨n, by omega, fun h hh j hj ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨hbwd_le, _⟩ := hC N hN_ge h hh; obtain ⟨_, hfwd_le⟩ := hC N hN_ge j hj
      have hC_bwd_nonneg : 0 ≤ C * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ)) :=
        mul_nonneg (zero_le_one.trans hC1) (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le)
      have h1 := (mul_le_mul hbwd_le hfwd_le (fwd_prod_inv_nonneg hw_pos _ _)
        hC_bwd_nonneg).trans_eq
        (show (C * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) *
            (C * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) =
          (C * C) * ((∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) *
            (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) by ring)
      exact (h1.trans_lt (mul_lt_mul_of_pos_left hN_lt.1 (by positivity))).trans_eq hCC_δ
    · obtain ⟨_, hfwd_le⟩ := hC N hN_ge j hj
      have h1 := (mul_le_mul hn_le_N hfwd_le (fwd_prod_inv_nonneg hw_pos _ _)
        (by positivity)).trans_eq
        (show (N : ℝ) * (C * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) =
          C * ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) by ring)
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hC_le_CC
        (mul_nonneg (by positivity) (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le))))
      exact (h2.trans_lt (mul_lt_mul_of_pos_left hN_lt.2 (by positivity))).trans_eq hCC_δ
  let n : ℕ → ℕ := fun k ↦ Classical.choose (hex k)
  have hn_spec (k : ℕ) := Classical.choose_spec (hex k)
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (hn_spec k).1) tendsto_id
  have hinv_k : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine superConvexCyclicityCriterion_bilateralWeightedBackwardShift_of_subseq hp
    (fun m : ℤ ↦ (w m : 𝕜)) hw_ne hbdd hn_top (fun h j ↦ ?_) (fun j ↦ ?_)
  · simp_rw [norm_ofReal_eq_of_pos hw_pos]
    refine squeeze_zero' (Eventually.of_forall fun k ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le) (fwd_prod_inv_nonneg hw_pos _ _))
      ((eventually_ge_atTop (max h.natAbs j.natAbs)).mono fun k hk ↦ ?_) hinv_k
    exact ((hn_spec k).2.1 h (Finset.mem_Icc.mpr (by omega))
      j (Finset.mem_Icc.mpr (by omega))).le
  · simp_rw [norm_ofReal_eq_of_pos hw_pos]
    refine squeeze_zero' (Eventually.of_forall fun k ↦
      mul_nonneg (by positivity) (fwd_prod_inv_nonneg hw_pos _ _))
      ((eventually_ge_atTop j.natAbs).mono fun k hk ↦ ?_) hinv_k
    exact ((hn_spec k).2.2 j (Finset.mem_Icc.mpr (by omega))).le

/-- **Theorem 4.6(ii)** (`superconvex-cyclic_WZ_.tex`, lines 350–353): under the hypotheses of
`superConvexCyclicityCriterion_bilateralWeightedBackwardShift_of_neg_lower_bound`, the bilateral
weighted backward shift $B$ is super convex-cyclic. -/
theorem isSuperConvexCyclic_bilateralWeightedBackwardShift_of_neg_lower_bound (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hneg_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ w r)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      max ((∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) < ε) :
    IsSuperConvexCyclic (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := secondCountableTopology_lp_int hp
  exact isSuperConvexCyclic_of_superConvexCyclicityCriterion
    (superConvexCyclicityCriterion_bilateralWeightedBackwardShift_of_neg_lower_bound hp w hw_pos
      hbdd hneg_lb hfreq)

/-- **Theorem 4.6(ii) (`Filter.liminf` formulation)** (`superconvex-cyclic_WZ_.tex`, lines
350–353): if $w_n \ge m > 0$ for all $n < 0$ and
$\liminf_{N \to \infty} \max\{(\prod_{s=0}^N w_{-s})(\prod_{s=0}^N w_s)^{-1},
  N(\prod_{s=0}^N w_s)^{-1}\} = 0$, then $B$ is super convex-cyclic. -/
theorem isSuperConvexCyclic_bilateralWeightedBackwardShift_of_neg_lower_bound_liminf (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hneg_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ w r)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop (fun N : ℕ ↦
      max ((∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)))
    (hliminf : Filter.liminf (fun N : ℕ ↦
      max ((∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)) atTop = 0) :
    IsSuperConvexCyclic (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) :=
  isSuperConvexCyclic_bilateralWeightedBackwardShift_of_neg_lower_bound hp w hw_pos hbdd hneg_lb
    fun _ hε ↦ Filter.frequently_lt_of_liminf_lt hcob (by linarith)

/-- **Theorem 4.3(i) (Convex-Cyclicity Criterion for invertible bilateral weighted shifts)**
(`superconvex-cyclic_WZ_.tex`, lines 309–314): an invertible bilateral weighted backward shift $B$
with $w_n \ge m > 0$ ($n \in \mathbb{Z}$) satisfies `ConvexCyclicityCriterion B` under the
frequently-small product condition of Theorem 4.3(i). -/
theorem convexCyclicityCriterion_invertible_bilateralWeightedBackwardShift (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hpos_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, m ≤ w r)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      max (((N : ℝ))⁻¹ * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ)))
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) < ε) :
    ConvexCyclicityCriterion (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  obtain ⟨m, hm_pos, hm⟩ := hpos_lb
  exact convexCyclicityCriterion_bilateralWeightedBackwardShift_of_neg_lower_bound hp w
    (fun r ↦ hm_pos.trans_le (hm r)) hbdd ⟨m, hm_pos, fun r _ ↦ hm r⟩ hfreq

/-- **Theorem 4.3(i)** (`superconvex-cyclic_WZ_.tex`, lines 309–314): under the hypotheses of
`convexCyclicityCriterion_invertible_bilateralWeightedBackwardShift`, $B$ is convex-cyclic. -/
theorem isConvexCyclic_invertible_bilateralWeightedBackwardShift (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hpos_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, m ≤ w r)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      max (((N : ℝ))⁻¹ * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ)))
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) < ε) :
    IsConvexCyclic (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := secondCountableTopology_lp_int hp
  exact isConvexCyclic_of_convexCyclicityCriterion
    (convexCyclicityCriterion_invertible_bilateralWeightedBackwardShift hp w hbdd hpos_lb hfreq)

/-- **Theorem 4.3(i) (`Filter.liminf` formulation)** (`superconvex-cyclic_WZ_.tex`, lines 309–314):
an invertible bilateral weighted backward shift $B$ with $w_n \ge m > 0$ ($n \in \mathbb{Z}$) and
$\liminf_{N \to \infty} \max\{N^{-1}\prod_{s=0}^N w_{-s}, N(\prod_{s=0}^N w_s)^{-1}\} = 0$ is
convex-cyclic. -/
theorem isConvexCyclic_invertible_bilateralWeightedBackwardShift_liminf (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hpos_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, m ≤ w r)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ ↦ max (((N : ℝ))⁻¹ * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ)))
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)))
    (hliminf : Filter.liminf
      (fun N : ℕ ↦ max (((N : ℝ))⁻¹ * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ)))
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)) atTop = 0) :
    IsConvexCyclic (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) :=
  isConvexCyclic_invertible_bilateralWeightedBackwardShift hp w hbdd hpos_lb
    fun _ hε ↦ Filter.frequently_lt_of_liminf_lt hcob (by linarith)

/-- **Theorem 4.3(ii) (Repaired Super Convex-Cyclicity Criterion for invertible bilateral weighted
shifts)** (`superconvex-cyclic_WZ_.tex`, lines 315–318): an invertible bilateral weighted backward
shift $B$ with $w_n \ge m > 0$ ($n \in \mathbb{Z}$) satisfies `SuperConvexCyclicityCriterion B`
under the repaired frequently-small product condition of Theorem 4.3(ii). -/
theorem superConvexCyclicityCriterion_invertible_bilateralWeightedBackwardShift (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hpos_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, m ≤ w r)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      max ((∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) < ε) :
    SuperConvexCyclicityCriterion
      (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  obtain ⟨m, hm_pos, hm⟩ := hpos_lb
  exact superConvexCyclicityCriterion_bilateralWeightedBackwardShift_of_neg_lower_bound hp w
    (fun r ↦ hm_pos.trans_le (hm r)) hbdd ⟨m, hm_pos, fun r _ ↦ hm r⟩ hfreq

/-- **Theorem 4.3(ii)** (`superconvex-cyclic_WZ_.tex`, lines 315–318): under the hypotheses of
`superConvexCyclicityCriterion_invertible_bilateralWeightedBackwardShift`, $B$ is super
convex-cyclic. -/
theorem isSuperConvexCyclic_invertible_bilateralWeightedBackwardShift (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hpos_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, m ≤ w r)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      max ((∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹) < ε) :
    IsSuperConvexCyclic (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := secondCountableTopology_lp_int hp
  exact isSuperConvexCyclic_of_superConvexCyclicityCriterion
    (superConvexCyclicityCriterion_invertible_bilateralWeightedBackwardShift hp w hbdd hpos_lb
      hfreq)

/-- **Theorem 4.3(ii) (`Filter.liminf` formulation)** (`superconvex-cyclic_WZ_.tex`, lines 315–318):
an invertible bilateral weighted backward shift $B$ with $w_n \ge m > 0$ ($n \in \mathbb{Z}$) and
$\liminf_{N \to \infty} \max\{(\prod_{s=0}^N w_{-s})(\prod_{s=0}^N w_s)^{-1},
  N(\prod_{s=0}^N w_s)^{-1}\} = 0$ is super convex-cyclic. -/
theorem isSuperConvexCyclic_invertible_bilateralWeightedBackwardShift_liminf (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hpos_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, m ≤ w r)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop (fun N : ℕ ↦
      max ((∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)))
    (hliminf : Filter.liminf (fun N : ℕ ↦
      max ((∏ s ∈ Finset.range (N + 1), w (-(s : ℤ))) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)
        ((N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)) atTop = 0) :
    IsSuperConvexCyclic (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) :=
  isSuperConvexCyclic_invertible_bilateralWeightedBackwardShift hp w hbdd hpos_lb
    fun _ hε ↦ Filter.frequently_lt_of_liminf_lt hcob (by linarith)

end Theorem46And43

end Papers.arxiv_2610_26978
