module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliasghar Sarizadeh, "Equicontinuity of the
   Hutchinson operator $F$ and sensitivity of $F_-$", arXiv:2601.18530,
   https://arxiv.org/abs/2601.18530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18530.TheoremA_Proof

/-!
# Theorem A, Backward Sensitivity at $K$, and Sharp Erratum Repair

Assembles the full proof of Theorem A (`\label{T1}`, Section 2 of `arXiv:2601.18530`) for the
9-generator circle IFS
$$\mathcal{F} = \{a, a^{-1}, b, b^{-1}, c_2, c_2^{-1}, c_3, c_3^{-1}, h\}$$
on $S^1 = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`), together with the counterexample and sharp
repair for the erratum on line 188 of `Sensitive_and_Equicontinuous_IFS.tex`:
- `fullTheoremA_forward_attractor`: $S^1$ is the global attractor of $F$ (`IsPhaseSpaceAttractor`).
- `fullTheoremA_forward_equicontinuous`: the forward Hutchinson operator $F$ is equicontinuous
  (`IsEquicontinuousOp (hutchinsonOpOfHomeo fullTheoremA_IFS)`).
- `fullTheoremA_backward_sensitive_at_cantor`: the backward Hutchinson operator $F_-$ is sensitive
  at $1/4 \in K$ (`IsSensitivePoint`), hence `¬ IsEquicontinuousOp`
  (`fullTheoremA_backward_not_equicontinuous`).
- `not_isSensitiveOp_of_symmetric_subIFS_dense`: general structural theorem showing that for any
  IFS $\mathcal{F}$ containing a symmetric subfamily $\mathcal{F}_0$ with a dense even-length
  $\mathcal{F}_0$-orbit at $x_0$, the inverse operator $F_-$ is equicontinuous at $x_0$ and
  therefore not globally sensitive (`¬ IsSensitiveOp`), refuting line 188 of the preprint.
- `fullTheoremA_backward_equicontinuous_outside_cantor`: specialization at $0 \in S^1 \setminus K$.
- `theorem_A_repaired`: combined repaired Theorem A statement.
-/

public section

namespace Papers.arxiv_2601_18530

open TopologicalSpace Metric Filter Dynamics

noncomputable section

section ForwardAttractorAndEquicontinuity

/-- Global phase-space attractor property of `fullTheoremA_IFS`: for every nonempty compact
$B \subseteq S^1$, $F^n(B) \to S^1$ in Hausdorff distance. -/
theorem fullTheoremA_forward_attractor : IsPhaseSpaceAttractor fullTheoremA_IFS :=
  isPhaseSpaceAttractor_of_minimal_attracting_fixed_point fullTheoremA_IFS
    fullTheoremA_IFS_isMinimal 8 (p := ((7 / 8 : ℝ) : UnitAddCircle)) (r₀ := 1 / 8)
    (by norm_num) fun y hy ↦ plH_locally_contracts_seven_eighths y hy

/-- Equicontinuity of the forward Hutchinson operator $F$ of `fullTheoremA_IFS`
(Theorem A). -/
theorem fullTheoremA_forward_equicontinuous :
    IsEquicontinuousOp (hutchinsonOpOfHomeo fullTheoremA_IFS) :=
  isEquicontinuousOp_of_minimal_attracting_fixed_point fullTheoremA_IFS
    fullTheoremA_IFS_isMinimal 8 (p := ((7 / 8 : ℝ) : UnitAddCircle)) (r₀ := 1 / 8)
    (by norm_num) fun y hy ↦ plH_locally_contracts_seven_eighths y hy

end ForwardAttractorAndEquicontinuity

section BackwardSensitivityAtCantor

private lemma plA_symm_coe_of_mem_Icc_1 {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 7 / 12) :
    plA.symm (cantorT0 t : UnitAddCircle) = (t : UnitAddCircle) :=
  plA.symm_apply_eq.mpr (plA_coe_of_mem_Icc_1 ht1 ht2).symm

private lemma plA_symm_iter_quarter_pow (k : ℕ) :
    (plA.symm)^[k] (((1 / 4 + (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ k : ℝ) : UnitAddCircle)) =
      ((1 / 2 : ℝ) : UnitAddCircle) := by
  induction k with
  | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
      congr 1; norm_num
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      have hT0 : cantorT0 (1 / 4 + (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ k) =
          1 / 4 + (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ (k + 1) := by
        rw [cantorT0_def, pow_succ']; ring
      have hpow_nonneg : 0 ≤ (1 / 3 : ℝ) ^ k := by positivity
      have hpow_le : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hb1 : 1 / 4 ≤ 1 / 4 + (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ k := by linarith
      have hb2 : 1 / 4 + (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ k ≤ 7 / 12 := by linarith
      rw [← hT0, plA_symm_coe_of_mem_Icc_1 hb1 hb2, ih]

private lemma inv_fullTheoremA_wordMap_of_symm (ω : ℕ → Fin 8) (n : ℕ) (x : UnitAddCircle) :
    ∃ ω' : ℕ → Fin 9,
      wordMap (invIFS fullTheoremA_IFS) ω' n x = wordMap fullCantorSymmIFS ω n x := by
  let hmap : Fin 8 → Fin 9 := fun i ↦
    match i.1 with
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2
    | 4 => 5
    | 5 => 4
    | 6 => 7
    | _ => 6
  have hgen : ∀ i : Fin 8, invIFS fullTheoremA_IFS (hmap i) = fullCantorSymmIFS i := by
    intro i
    fin_cases i
    · rw [invIFS_apply]; dsimp [hmap]
      simp only [fullTheoremA_IFS_1, fullCantorSymmIFS_0, Homeomorph.symm_symm]
    · rw [invIFS_apply]; dsimp [hmap]
      simp only [fullTheoremA_IFS_0, fullCantorSymmIFS_1]
    · rw [invIFS_apply]; dsimp [hmap]
      simp only [fullTheoremA_IFS_3, fullCantorSymmIFS_2, Homeomorph.symm_symm]
    · rw [invIFS_apply]; dsimp [hmap]
      simp only [fullTheoremA_IFS_2, fullCantorSymmIFS_3]
    · rw [invIFS_apply]; dsimp [hmap]
      simp only [fullTheoremA_IFS_5, fullCantorSymmIFS_4, Homeomorph.symm_symm]
    · rw [invIFS_apply]; dsimp [hmap]
      simp only [fullTheoremA_IFS_4, fullCantorSymmIFS_5]
    · rw [invIFS_apply]; dsimp [hmap]
      simp only [fullTheoremA_IFS_7, fullCantorSymmIFS_6, Homeomorph.symm_symm]
    · rw [invIFS_apply]; dsimp [hmap]
      simp only [fullTheoremA_IFS_6, fullCantorSymmIFS_7]
  refine ⟨fun k ↦ hmap (ω k), ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [wordMap_succ, wordMap_succ, ih, hgen]

private lemma cantorCircleSet_dist_seven_eighths_ge {z : UnitAddCircle}
    (hz : z ∈ cantorCircleSet) :
    1 / 8 ≤ dist ((7 / 8 : ℝ) : UnitAddCircle) z := by
  rw [mem_cantorCircleSet_iff_exists_real] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨hu1, hu2⟩ := cantorRealSet_subset_Icc hu
  rw [UnitAddCircle.dist_coe_eq_min ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩]
  have ha1 : 0 ≤ (7 / 8 : ℝ) - u := by linarith
  rw [abs_of_nonneg ha1]
  refine le_min ?_ ?_ <;> linarith

/-- Backward sensitivity of $F_-$ at $1/4 \in K$ (Theorem A): arbitrarily close to
$1/4$, points in the adjacent Cantor gap are mapped by $F_-^N$ to within $1/16$ of $7/8$, while
$F_-^N(\{1/4\}) \subseteq K$ remains at distance at least $1/8$ from $7/8$. -/
theorem fullTheoremA_backward_sensitive_at_cantor :
    IsSensitivePoint (hutchinsonOpOfHomeo (invIFS fullTheoremA_IFS))
      ((1 / 4 : ℝ) : UnitAddCircle) := by
  refine isSensitivePoint_of_exists_jump (hutchinsonOpOfHomeo (invIFS fullTheoremA_IFS))
    (ε := 1 / 16) (by norm_num) fun δ hδ ↦ ?_
  let η : ℝ := min δ (1 / 4)
  have hη : 0 < η := lt_min hδ (by norm_num)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (mul_pos (by norm_num : (0 : ℝ) < 4) hη)
    (by norm_num : (1 / 3 : ℝ) < 1)
  let t : ℝ := 1 / 4 + (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ k
  have hdist_t : dist (t : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle) < δ := by
    have hle := UnitAddCircle.dist_coe_le_abs_add_int_sub t (1 / 4) 0
    simp only [Int.cast_zero, add_zero] at hle
    have habs : |t - 1 / 4| < η := by
      dsimp [t]
      have hsub : 1 / 4 + (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ k - 1 / 4 =
          (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ k := by ring
      rw [hsub, abs_of_pos (by positivity)]
      linarith
    exact lt_of_lt_of_le (lt_of_le_of_lt hle habs) (min_le_left _ _)
  have h78_mem : ((7 / 8 : ℝ) : UnitAddCircle) ∈
      Metric.ball ((7 / 8 : ℝ) : UnitAddCircle) (1 / 16) ∩ (gapParam '' Set.Ioo (0 : ℝ) 1) := by
    refine ⟨Metric.mem_ball_self (by norm_num), ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
    rw [gapParam_def]; congr 1; norm_num
  obtain ⟨m, ωm, hωm⟩ := gapMobius_dense_in_gap (s₀ := 1 / 2) (by norm_num) (by norm_num)
    Metric.isOpen_ball ⟨_, h78_mem⟩
  obtain ⟨ωm', hωm'⟩ := inv_fullTheoremA_wordMap_of_symm ωm m (gapParam (1 / 2))
  let ω₁ : ℕ → Fin 9 := fun j ↦ if j < k then 0 else if j = k then 2 else ωm' (j - (k + 1))
  have hstep1 : wordMap (invIFS fullTheoremA_IFS) ω₁ k (t : UnitAddCircle) =
      ((1 / 2 : ℝ) : UnitAddCircle) := by
    have hcongr : ∀ r : ℕ, r ≤ k →
        wordMap (invIFS fullTheoremA_IFS) ω₁ r (t : UnitAddCircle) =
          (plA.symm)^[r] (t : UnitAddCircle) := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ihr =>
          rw [wordMap_succ, Function.iterate_succ_apply', ihr (Nat.le_of_succ_le hr)]
          have hlt : r < k := hr
          simp only [ω₁, hlt, ↓reduceIte, invIFS_apply, fullTheoremA_IFS_0]
    rw [hcongr k le_rfl]
    exact plA_symm_iter_quarter_pow k
  have hstep2 : wordMap (invIFS fullTheoremA_IFS) ω₁ (k + 1) (t : UnitAddCircle) =
      gapParam (1 / 2) := by
    rw [wordMap_succ, hstep1]
    have hnot : ¬ k < k := Nat.lt_irrefl k
    simp only [ω₁, hnot, ↓reduceIte, invIFS_apply, fullTheoremA_IFS_2]
    have hB0 : plB (0 : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
      have h0 : ((0 : ℝ) : UnitAddCircle) = (0 : UnitAddCircle) := @AddCircle.coe_zero ℝ _ (1 : ℝ)
      rw [← h0, plB_coe_of_mem_Icc_0 (by norm_num) (by norm_num)]
      congr 1; ring
    have hgap0 : gapParam (1 / 2) = (0 : UnitAddCircle) := by
      rw [gapParam_def]
      have h1 : (3 / 4 + (1 / 2) / 2 : ℝ) = (1 : ℝ) := by norm_num
      rw [h1, AddCircle.coe_period 1]
    rw [hgap0]
    exact plB.symm_apply_eq.mpr hB0.symm
  have hstep3 : ∀ r : ℕ,
      wordMap (invIFS fullTheoremA_IFS) ω₁ (k + 1 + r) (t : UnitAddCircle) =
        wordMap (invIFS fullTheoremA_IFS) ωm' r (gapParam (1 / 2)) := by
    intro r
    induction r with
    | zero => simpa using hstep2
    | succ r ihr =>
        rw [← Nat.add_assoc, wordMap_succ, wordMap_succ, ihr]
        have hlt1 : ¬ k + 1 + r < k := by omega
        have hne1 : k + 1 + r ≠ k := by omega
        have hsub : k + 1 + r - (k + 1) = r := by omega
        simp only [ω₁, hlt1, hne1, ↓reduceIte, hsub]
  let N : ℕ := k + 1 + m
  let yN : UnitAddCircle := wordMap (invIFS fullTheoremA_IFS) ω₁ N (t : UnitAddCircle)
  have hyN_ball : dist yN ((7 / 8 : ℝ) : UnitAddCircle) < 1 / 16 := by
    dsimp [yN, N]
    rw [hstep3 m, hωm']
    simpa [Metric.mem_ball] using hωm
  refine ⟨(t : UnitAddCircle), hdist_t, N, ?_⟩
  let S₁ := (((hutchinsonOpOfHomeo (invIFS fullTheoremA_IFS))^[N]
    {(t : UnitAddCircle)} : NonemptyCompacts UnitAddCircle) : Set UnitAddCircle)
  let S₂ := (((hutchinsonOpOfHomeo (invIFS fullTheoremA_IFS))^[N]
    {((1 / 4 : ℝ) : UnitAddCircle)} : NonemptyCompacts UnitAddCircle) : Set UnitAddCircle)
  have hyN_mem : yN ∈ S₁ :=
    wordMap_mem_hutchinsonOp_iterate (invIFS fullTheoremA_IFS) ω₁ N (t : UnitAddCircle)
  have hS₂_comp : IsCompact S₂ := NonemptyCompacts.isCompact _
  have hS₂_ne : S₂.Nonempty := NonemptyCompacts.nonempty _
  obtain ⟨z, hzS₂, hinf_eq⟩ := hS₂_comp.exists_infDist_eq_dist hS₂_ne yN
  have hz_cantor : z ∈ cantorCircleSet := by
    obtain ⟨ωz, rfl⟩ := exists_word_of_mem_hutchinsonOp_iterate (invIFS fullTheoremA_IFS)
      N ((1 / 4 : ℝ) : UnitAddCircle) z hzS₂
    exact invWordMap_fullTheoremA_mem_cantorCircleSet ωz N one_fourth_mem_cantorCircleSet
  have hz78 : 1 / 8 ≤ dist ((7 / 8 : ℝ) : UnitAddCircle) z :=
    cantorCircleSet_dist_seven_eighths_ge hz_cantor
  have hyz : 1 / 16 ≤ dist yN z := by
    have htri := dist_triangle ((7 / 8 : ℝ) : UnitAddCircle) yN z
    rw [dist_comm ((7 / 8 : ℝ) : UnitAddCircle) yN] at htri
    linarith
  have hfin : Metric.hausdorffEDist S₁ S₂ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (NonemptyCompacts.nonempty _) hS₂_ne
      (NonemptyCompacts.isCompact _).isBounded hS₂_comp.isBounded
  have hinf_le := Metric.infDist_le_hausdorffDist_of_mem hyN_mem hfin
  linarith

/-- The backward Hutchinson operator $F_-$ of `fullTheoremA_IFS` is not equicontinuous
(Theorem A). -/
theorem fullTheoremA_backward_not_equicontinuous :
    ¬ IsEquicontinuousOp (hutchinsonOpOfHomeo (invIFS fullTheoremA_IFS)) := by
  rw [isEquicontinuousOp_iff_forall]
  push Not
  exact ⟨((1 / 4 : ℝ) : UnitAddCircle), fullTheoremA_backward_sensitive_at_cantor⟩

end BackwardSensitivityAtCantor

section BackwardEquicontinuityOutsideCantorAndRepair

/-- **General refutation of line 188 / global sensitivity of $F_-$:** Whenever a finite IFS
$\mathcal{F} : \mathrm{Fin}(k + 1) \to X \simeqₜ X$ on a compact metric space contains a symmetric
subfamily $\mathcal{F}_0 : \mathrm{Fin}\, k \to X \simeqₜ X$ whose even-length orbit at a point
$x_0 \in X$ is dense in $X$, the backward Hutchinson operator $F_-$ is equicontinuous at $x_0$
(`IsEquicontinuousPoint`) and therefore **not** globally sensitive (`¬ IsSensitiveOp`). -/
theorem not_isSensitiveOp_of_symmetric_subIFS_dense {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : ℕ} (F : Fin (k + 1) → X ≃ₜ X) (F₀ : Fin k → X ≃ₜ X)
    (hsymm : IsSymmetricIFS F₀) (hsub : ∀ i : Fin k, ∃ j : Fin (k + 1), F j = F₀ i)
    {x₀ : X}
    (hdense : Dense {y : X | ∃ (m : ℕ) (ω : ℕ → Fin k), wordMap F₀ ω (2 * m) x₀ = y}) :
    IsEquicontinuousPoint (hutchinsonOpOfHomeo (invIFS F)) x₀ ∧
      ¬ IsSensitiveOp (hutchinsonOpOfHomeo (invIFS F)) := by
  have heq : IsEquicontinuousPoint (hutchinsonOpOfHomeo (invIFS F)) x₀ := by
    rw [isEquicontinuousPoint_iff, Metric.continuousAt_iff]
    intro ε hε
    rcases eq_or_ne k 0 with rfl | hk_ne
    · have hsubsing : ∀ x : X, dist x x₀ < ε / 4 := by
        intro x
        obtain ⟨y, hy_ball, ⟨m, ω, hy_eq⟩⟩ := hdense.inter_open_nonempty
          (Metric.ball x (ε / 4)) Metric.isOpen_ball ⟨x, Metric.mem_ball_self (by linarith)⟩
        have hm0 : 2 * m = 0 := by
          cases m with
          | zero => rfl
          | succ m => exact Fin.elim0 (ω 0)
        rw [hm0, wordMap_zero] at hy_eq
        subst hy_eq
        simpa [Metric.mem_ball, dist_comm] using hy_ball
      refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
      rw [dist_toHutchinsonDist]
      refine lt_of_le_of_lt (hutchinsonSupDist_le_of_forall _ fun n ↦ ?_) (by linarith : ε / 2 < ε)
      refine Metric.hausdorffDist_le_of_mem_dist (by linarith) ?_ ?_
      · intro a ha
        obtain ⟨ω, rfl⟩ := exists_word_of_mem_hutchinsonOp_iterate (invIFS F) n x a ha
        refine ⟨wordMap (invIFS F) ω n x₀,
          wordMap_mem_hutchinsonOp_iterate _ ω n x₀, ?_⟩
        have htri := dist_triangle (wordMap (invIFS F) ω n x) x₀ (wordMap (invIFS F) ω n x₀)
        have h1 := hsubsing (wordMap (invIFS F) ω n x)
        have h2 := hsubsing (wordMap (invIFS F) ω n x₀)
        rw [dist_comm x₀] at htri
        linarith
      · intro b hb
        obtain ⟨ω, rfl⟩ := exists_word_of_mem_hutchinsonOp_iterate (invIFS F) n x₀ b hb
        refine ⟨wordMap (invIFS F) ω n x,
          wordMap_mem_hutchinsonOp_iterate _ ω n x, ?_⟩
        have htri := dist_triangle (wordMap (invIFS F) ω n x₀) x₀ (wordMap (invIFS F) ω n x)
        have h1 := hsubsing (wordMap (invIFS F) ω n x₀)
        have h2 := hsubsing (wordMap (invIFS F) ω n x)
        rw [dist_comm x₀] at htri
        linarith
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
      let i₀ : Fin k := ⟨0, hk_pos⟩
      have hgen_inv : ∀ i : Fin k, ∃ j : Fin (k + 1), invIFS F j = F₀ i := by
        intro i
        obtain ⟨i', hi'⟩ := hsymm i
        obtain ⟨j, hj⟩ := hsub i'
        refine ⟨j, ?_⟩
        rw [invIFS_apply, hj, hi', Homeomorph.symm_symm]
      have hword_inv : ∀ (n : ℕ) (ω : ℕ → Fin k) (x : X),
          ∃ ω' : ℕ → Fin (k + 1), wordMap (invIFS F) ω' n x = wordMap F₀ ω n x := by
        intro n ω x
        choose idx hidx using hgen_inv
        refine ⟨fun r ↦ idx (ω r), ?_⟩
        induction n with
        | zero => rfl
        | succ n ih => rw [wordMap_succ, wordMap_succ, ih, hidx]
      have hloop2 : ∀ (d : ℕ) (x : X),
          ∃ (ω_loop : ℕ → Fin k), wordMap F₀ ω_loop (2 * d) x = x := by
        intro d x
        obtain ⟨i₁, hi₁⟩ := hsymm i₀
        refine ⟨fun r ↦ if Even r then i₀ else i₁, ?_⟩
        induction d with
        | zero => rfl
        | succ d ihd =>
            have h2 : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
            rw [h2, wordMap_succ, wordMap_succ, ihd]
            have hev : Even (2 * d) := even_two_mul d
            have hodd : ¬ Even (2 * d + 1) := by simp
            simp only [hev, hodd, ↓reduceIte, hi₁, Homeomorph.symm_apply_apply]
      obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous (F₀ i₀).continuous) (ε / 4) (by linarith)
      let rcov : ℝ := min (ε / 4) η₀
      have hrcov_pos : 0 < rcov := lt_min (by linarith) hη₀_pos
      have hcov : ∀ z : X, ∃ (m : ℕ) (ω : ℕ → Fin k),
          dist z (wordMap F₀ ω (2 * m) x₀) < rcov := by
        intro z
        obtain ⟨y, hy_ball, ⟨m, ω, rfl⟩⟩ := hdense.inter_open_nonempty
          (Metric.ball z rcov) Metric.isOpen_ball ⟨z, Metric.mem_ball_self hrcov_pos⟩
        exact ⟨m, ω, by simpa [Metric.mem_ball, dist_comm] using hy_ball⟩
      choose mc ωc hmc using hcov
      obtain ⟨t, ht⟩ := (isCompact_univ (X := X)).elim_finite_subcover
        (fun z : X ↦ Metric.ball (wordMap F₀ (ωc z) (2 * mc z) x₀) rcov)
        (fun _ ↦ Metric.isOpen_ball)
        (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, by simpa [Metric.mem_ball, dist_comm] using hmc z⟩)
      let Mmax : ℕ := t.attach.sup fun z ↦ mc z.1
      let N : ℕ := 2 * Mmax
      have hδ_even : ∀ z : X, ∃ δ > 0, ∀ x : X, dist x x₀ < δ →
          dist (wordMap F₀ (ωc z) (2 * mc z) x) (wordMap F₀ (ωc z) (2 * mc z) x₀) < ε / 4 := by
        intro z
        exact Metric.continuousAt_iff.mp
          (continuous_wordMap F₀ (ωc z) (2 * mc z)).continuousAt (ε / 4) (by linarith)
      have hδ_odd : ∀ z : X, ∃ δ > 0, ∀ x : X, dist x x₀ < δ →
          dist (F₀ i₀ (wordMap F₀ (ωc z) (2 * mc z) x))
            (F₀ i₀ (wordMap F₀ (ωc z) (2 * mc z) x₀)) < ε / 4 := by
        intro z
        exact Metric.continuousAt_iff.mp
          ((F₀ i₀).continuous.comp (continuous_wordMap F₀ (ωc z) (2 * mc z))).continuousAt
          (ε / 4) (by linarith)
      choose δe hδe_pos hδe using hδ_even
      choose δo hδo_pos hδo using hδ_odd
      have hδ_init : ∀ n : ℕ, ∃ δ > 0, ∀ x : X, dist x x₀ < δ →
          Metric.hausdorffDist
            (((hutchinsonOpOfHomeo (invIFS F))^[n] {x} : NonemptyCompacts X) : Set X)
            (((hutchinsonOpOfHomeo (invIFS F))^[n] {x₀} : NonemptyCompacts X) : Set X) ≤ ε / 2 := by
        intro n
        obtain ⟨δn, hδn_pos, hδn⟩ := exists_delta_hausdorffDist_iterate_lt (invIFS F) n (ε := ε / 2)
          (by linarith)
        exact ⟨δn, hδn_pos, fun x hx ↦ hδn x x₀ hx⟩
      choose δi hδi_pos hδi using hδ_init
      let δ₁ : ℝ := t.attach.inf' (by
        by_cases hte : t.Nonempty
        · exact hte.attach
        · rw [Finset.not_nonempty_iff_eq_empty] at hte
          have hmem := ht (Set.mem_univ x₀)
          simp [hte] at hmem) fun z ↦ min (δe z.1) (δo z.1)
      have hδ₁_pos : 0 < δ₁ := by
        rw [Finset.lt_inf'_iff]
        intro z _
        exact lt_min (hδe_pos z.1) (hδo_pos z.1)
      have hex_δ₂ : ∀ K : ℕ, ∃ δ₂ > 0, ∀ n < K, ∀ x : X, dist x x₀ < δ₂ →
          Metric.hausdorffDist
            (((hutchinsonOpOfHomeo (invIFS F))^[n] {x} : NonemptyCompacts X) : Set X)
            (((hutchinsonOpOfHomeo (invIFS F))^[n] {x₀} : NonemptyCompacts X) : Set X) ≤ ε / 2 := by
        intro K
        induction K with
        | zero => exact ⟨1, zero_lt_one, fun n hn ↦ by omega⟩
        | succ M ihM =>
            obtain ⟨d₁, hd₁_pos, hd₁⟩ := ihM
            refine ⟨min d₁ (δi M), lt_min hd₁_pos (hδi_pos M), fun n hn x hx ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
            · exact hd₁ n hlt x (lt_of_lt_of_le hx (min_le_left _ _))
            · exact hδi n x (lt_of_lt_of_le hx (min_le_right _ _))
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hex_δ₂ N
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx ↦ ?_⟩
      rw [dist_toHutchinsonDist]
      refine lt_of_le_of_lt (hutchinsonSupDist_le_of_forall _ fun n ↦ ?_)
        (by linarith : 3 * ε / 4 < ε)
      by_cases hnN : n < N
      · exact le_trans (hδ₂ n hnN x (lt_of_lt_of_le hx (min_le_right _ _))) (by linarith)
      · have hn_ge : N ≤ n := Nat.not_lt.mp hnN
        have hdense_ball : ∀ u : X, dist u x₀ < δ₁ → ∀ w : X,
            ∃ y ∈ (((hutchinsonOpOfHomeo (invIFS F))^[n] {u} : NonemptyCompacts X) : Set X),
              dist w y ≤ 3 * ε / 4 := by
          intro u hu w
          rcases Nat.even_or_odd n with ⟨hn_half, h_even⟩ | ⟨hn_half, h_odd⟩
          · have hw_cov := ht (Set.mem_univ w)
            simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hw_cov
            rcases hw_cov with ⟨z, hzt, hwz⟩
            have hu_z : dist u x₀ < min (δe z) (δo z) :=
              lt_of_lt_of_le hu (Finset.inf'_le (f := fun v : {v // v ∈ t} ↦ min (δe v.1) (δo v.1))
                (Finset.mem_attach t ⟨z, hzt⟩))
            have hm_le : mc z ≤ Mmax := Finset.le_sup (f := fun v : {v // v ∈ t} ↦ mc v.1)
              (Finset.mem_attach t ⟨z, hzt⟩)
            have hd_le : mc z ≤ hn_half := by dsimp [N] at hn_ge; omega
            let d : ℕ := hn_half - mc z
            have hsum : 2 * mc z + 2 * d = n := by omega
            obtain ⟨ω_loop, hloop⟩ := hloop2 d (wordMap F₀ (ωc z) (2 * mc z) u)
            let ω_full : ℕ → Fin k :=
              fun r ↦ if r < 2 * mc z then ωc z r else ω_loop (r - 2 * mc z)
            have hw_eq : wordMap F₀ ω_full n u = wordMap F₀ (ωc z) (2 * mc z) u := by
              rw [← hsum]
              exact (wordMap_append F₀ (ωc z) ω_loop (2 * mc z) (2 * d) u).trans (by rw [hloop])
            obtain ⟨ω', hω'⟩ := hword_inv n ω_full u
            refine ⟨wordMap (invIFS F) ω' n u,
              wordMap_mem_hutchinsonOp_iterate _ ω' n u, ?_⟩
            rw [hω', hw_eq]
            have h1 := hδe z u (lt_of_lt_of_le hu_z (min_le_left _ _))
            have hwz' : dist w (wordMap F₀ (ωc z) (2 * mc z) x₀) < ε / 4 :=
              lt_of_lt_of_le hwz (min_le_left _ _)
            have htri := dist_triangle w (wordMap F₀ (ωc z) (2 * mc z) x₀)
              (wordMap F₀ (ωc z) (2 * mc z) u)
            rw [dist_comm (wordMap F₀ (ωc z) (2 * mc z) x₀)] at htri
            linarith
          · have hw_cov := ht (Set.mem_univ ((F₀ i₀).symm w))
            simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hw_cov
            rcases hw_cov with ⟨z, hzt, hwz⟩
            have hu_z : dist u x₀ < min (δe z) (δo z) :=
              lt_of_lt_of_le hu (Finset.inf'_le (f := fun v : {v // v ∈ t} ↦ min (δe v.1) (δo v.1))
                (Finset.mem_attach t ⟨z, hzt⟩))
            have hm_le : mc z ≤ Mmax := Finset.le_sup (f := fun v : {v // v ∈ t} ↦ mc v.1)
              (Finset.mem_attach t ⟨z, hzt⟩)
            have hd_le : mc z ≤ hn_half := by dsimp [N] at hn_ge; omega
            let d : ℕ := hn_half - mc z
            have hsum : (2 * mc z + 1) + 2 * d = n := by omega
            let v₀ : X := F₀ i₀ (wordMap F₀ (ωc z) (2 * mc z) u)
            obtain ⟨ω_loop, hloop⟩ := hloop2 d v₀
            let ω_prefix : ℕ → Fin k := fun r ↦ if r < 2 * mc z then ωc z r else i₀
            let ω_full : ℕ → Fin k := fun r ↦
              if r < 2 * mc z + 1 then ω_prefix r else ω_loop (r - (2 * mc z + 1))
            have hpref : wordMap F₀ ω_prefix (2 * mc z + 1) u = v₀ := by
              rw [wordMap_succ]
              have hnot : ¬ 2 * mc z < 2 * mc z := Nat.lt_irrefl _
              simp only [ω_prefix, hnot, ↓reduceIte]
              congr 1
              have hcongr : ∀ (s : ℕ) (a b : ℕ → Fin k) (v : X),
                  (∀ r < s, a r = b r) → wordMap F₀ a s v = wordMap F₀ b s v := by
                intro s a b v hab
                induction s with
                | zero => rfl
                | succ s ihs =>
                    simp only [wordMap_succ]
                    rw [hab s (Nat.lt_succ_self s), ihs (fun r hr ↦ hab r (Nat.lt_succ_of_lt hr))]
              exact hcongr (2 * mc z) ω_prefix (ωc z) u fun r hr ↦ by simp [ω_prefix, hr]
            have hw_eq : wordMap F₀ ω_full n u = v₀ := by
              rw [← hsum]
              exact (wordMap_append F₀ ω_prefix ω_loop (2 * mc z + 1) (2 * d) u).trans
                (by rw [hpref, hloop])
            obtain ⟨ω', hω'⟩ := hword_inv n ω_full u
            refine ⟨wordMap (invIFS F) ω' n u,
              wordMap_mem_hutchinsonOp_iterate _ ω' n u, ?_⟩
            rw [hω', hw_eq]
            have hwz' : dist ((F₀ i₀).symm w) (wordMap F₀ (ωc z) (2 * mc z) x₀) < η₀ :=
              lt_of_lt_of_le hwz (min_le_right _ _)
            have hw_f : dist w (F₀ i₀ (wordMap F₀ (ωc z) (2 * mc z) x₀)) < ε / 4 := by
              simpa using hη₀ hwz'
            have h1 := hδo z u (lt_of_lt_of_le hu_z (min_le_right _ _))
            have htri := dist_triangle w (F₀ i₀ (wordMap F₀ (ωc z) (2 * mc z) x₀)) v₀
            rw [dist_comm (F₀ i₀ (wordMap F₀ (ωc z) (2 * mc z) x₀))] at htri
            linarith
        refine Metric.hausdorffDist_le_of_mem_dist (by linarith) ?_ ?_
        · intro a ha
          obtain ⟨b, hb, hba⟩ := hdense_ball x₀ (Metric.mem_ball_self hδ₁_pos) a
          exact ⟨b, hb, hba⟩
        · intro b hb
          obtain ⟨a, ha, hab⟩ := hdense_ball x (lt_of_lt_of_le hx (min_le_left _ _)) b
          exact ⟨a, ha, hab⟩
  exact ⟨heq, not_isSensitiveOp_of_isEquicontinuousPoint (hutchinsonOpOfHomeo (invIFS F)) heq⟩

/-- **Counterexample to line 188 of `arXiv:2601.18530`:** Although `fullTheoremA_IFS` satisfies all
hypotheses of Section 2 (minimal forward dynamics, symmetric Cantor-preserving subfamily
`fullCantorSymmIFS` with dense orbits on $S^1 \setminus K$, $K \subsetneq h(K)$, and attracting
fixed point $7/8 \in S^1 \setminus K$), the point $0 \in S^1 \setminus K$ is an **equicontinuous
point** of $F_-$, so $F_-$ is **not** globally sensitive (`¬ IsSensitiveOp`). -/
theorem fullTheoremA_backward_equicontinuous_outside_cantor :
    (0 : UnitAddCircle) ∉ cantorCircleSet ∧
      IsEquicontinuousPoint (hutchinsonOpOfHomeo (invIFS fullTheoremA_IFS))
        (0 : UnitAddCircle) ∧
      ¬ IsSensitiveOp (hutchinsonOpOfHomeo (invIFS fullTheoremA_IFS)) := by
  have h0_not_K : (0 : UnitAddCircle) ∉ cantorCircleSet := by
    rw [mem_cantorCircleSet_iff_exists_real]
    rintro ⟨t, ht, hcoe⟩
    obtain ⟨ht1, ht2⟩ := cantorRealSet_subset_Icc ht
    have h0 : ((0 : ℝ) : UnitAddCircle) = (0 : UnitAddCircle) := @AddCircle.coe_zero ℝ _ (1 : ℝ)
    rw [← h0] at hcoe
    have heq := UnitAddCircle.injOn_coe_Ico (a := 0) (x₁ := t) (x₂ := 0)
      ⟨by linarith, by linarith⟩ (by norm_num) hcoe
    linarith
  have hdense_even : Dense {y : UnitAddCircle |
      ∃ (m : ℕ) (ω : ℕ → Fin 8), wordMap fullCantorSymmIFS ω (2 * m) (0 : UnitAddCircle) = y} := by
    rw [dense_iff_inter_open]
    intro U hUopen hUne
    have h0_gap : gapParam (1 / 2) = (0 : UnitAddCircle) := by
      rw [gapParam_def]
      have h1 : (3 / 4 + (1 / 2) / 2 : ℝ) = (1 : ℝ) := by norm_num
      rw [h1, AddCircle.coe_period 1]
    obtain ⟨s₁, n₂, ω₂, hs₁0, hs₁1, hω₂⟩ := exists_symm_word_from_gap_to_open hUopen hUne
    let V : Set UnitAddCircle := {x : UnitAddCircle | wordMap fullCantorSymmIFS ω₂ n₂ x ∈ U}
    have hVopen : IsOpen V := hUopen.preimage (continuous_wordMap fullCantorSymmIFS ω₂ n₂)
    obtain ⟨n₁, ω₁, hω₁⟩ := gapMobius_dense_in_gap (s₀ := 1 / 2) (by norm_num) (by norm_num)
      hVopen ⟨gapParam s₁, hω₂, s₁, ⟨hs₁0, hs₁1⟩, rfl⟩
    let n : ℕ := n₁ + n₂
    let ω : ℕ → Fin 8 := fun j ↦ if j < n₁ then ω₁ j else ω₂ (j - n₁)
    have hω_in_U : wordMap fullCantorSymmIFS ω n (0 : UnitAddCircle) ∈ U := by
      dsimp [n]
      rw [wordMap_append, ← h0_gap]
      exact hω₁
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨wordMap fullCantorSymmIFS ω n (0 : UnitAddCircle), hω_in_U, m, ω, ?_⟩
      rw [hm, two_mul]
    · let ω' : ℕ → Fin 8 := fun j ↦ if j < 1 then (fun _ : ℕ ↦ (0 : Fin 8)) j else ω (j - 1)
      have hstep0 : wordMap fullCantorSymmIFS ω' (2 * (m + 1)) (0 : UnitAddCircle) =
          wordMap fullCantorSymmIFS ω n (0 : UnitAddCircle) := by
        have hlen : 2 * (m + 1) = 1 + n := by omega
        rw [hlen, wordMap_append]
        have h1step : wordMap fullCantorSymmIFS (fun _ : ℕ ↦ (0 : Fin 8)) 1 (0 : UnitAddCircle) =
            (0 : UnitAddCircle) := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, wordMap_succ, wordMap_zero,
            fullCantorSymmIFS_0, plA_zero]
        rw [h1step]
      refine ⟨wordMap fullCantorSymmIFS ω n (0 : UnitAddCircle), hω_in_U, m + 1, ω', hstep0⟩
  have hsub : ∀ i : Fin 8, ∃ j : Fin 9, fullTheoremA_IFS j = fullCantorSymmIFS i := by
    intro i
    refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
    fin_cases i <;> rfl
  exact ⟨h0_not_K, not_isSensitiveOp_of_symmetric_subIFS_dense fullTheoremA_IFS fullCantorSymmIFS
    fullCantorSymmIFS_isSymmetric hsub hdense_even⟩

/-- **Repaired Theorem A (`\label{T1}` of `arXiv:2601.18530`):** For the minimal 9-generator
circle IFS `fullTheoremA_IFS` ($\mathcal{F} = \mathcal{F}_0 \cup \{h\}$), $S^1$ is the global
attractor of $F$, the forward Hutchinson operator $F$ is equicontinuous, and the backward
Hutchinson operator $F_-$ is sensitive at $1/4 \in K$ (hence not equicontinuous), while $F_-$
remains equicontinuous at $0 \in S^1 \setminus K$ (so $F_-$ is not globally sensitive). -/
theorem theorem_A_repaired :
    IsMinimalIFS fullTheoremA_IFS ∧
      IsPhaseSpaceAttractor fullTheoremA_IFS ∧
      IsEquicontinuousOp (hutchinsonOpOfHomeo fullTheoremA_IFS) ∧
      IsSensitivePoint (hutchinsonOpOfHomeo (invIFS fullTheoremA_IFS))
        ((1 / 4 : ℝ) : UnitAddCircle) ∧
      ¬ IsEquicontinuousOp (hutchinsonOpOfHomeo (invIFS fullTheoremA_IFS)) ∧
      IsEquicontinuousPoint (hutchinsonOpOfHomeo (invIFS fullTheoremA_IFS))
        (0 : UnitAddCircle) ∧
      ¬ IsSensitiveOp (hutchinsonOpOfHomeo (invIFS fullTheoremA_IFS)) :=
  ⟨fullTheoremA_IFS_isMinimal,
   fullTheoremA_forward_attractor,
   fullTheoremA_forward_equicontinuous,
   fullTheoremA_backward_sensitive_at_cantor,
   fullTheoremA_backward_not_equicontinuous,
   fullTheoremA_backward_equicontinuous_outside_cantor.2.1,
   fullTheoremA_backward_equicontinuous_outside_cantor.2.2⟩

end BackwardEquicontinuityOutsideCantorAndRepair

end

end Papers.arxiv_2601_18530
