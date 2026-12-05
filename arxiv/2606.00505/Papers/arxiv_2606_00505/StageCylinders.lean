module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wai Lee, "Prescribed realisation of
   longest runs in continued fractions", arXiv:2606.00505, https://arxiv.org/abs/2606.00505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00505.Distortion

import Mathlib.Data.Fintype.Pi

/-!
# Stage Cylinders and Projection Map $\pi_{\lambda,f,M,B}$

Formalizes the unexpanded free prefixes `freePrefix`, the stage-$k$ cylinder family
$\mathscr{C}_k(\mathcal{K}_{\lambda,f,M,B})$ (`stageCylinders`), positional extraction
(`extractOffset`, `freeStageIndex`, `extractDigit`), and the projection map
$\pi_{\lambda,f,M,B}$ (`piMap`) of Ying Wai Lee, *Prescribed realisation of longest runs in
continued fractions* (`arXiv:2606.00505`, Section 5).

## Main declarations

- `Papers.arxiv_2606_00505.freePrefix`, `Papers.arxiv_2606_00505.extractOffset`
- `Papers.arxiv_2606_00505.stageCylinders`,
  `Papers.arxiv_2606_00505.stageCylinders_finite`,
  `Papers.arxiv_2606_00505.stageCylinders_unique`,
  `Papers.arxiv_2606_00505.cantorSet_eq_sUnion_stageCylinders`
- `Papers.arxiv_2606_00505.freeStageIndex`, `Papers.arxiv_2606_00505.extractDigit`,
  `Papers.arxiv_2606_00505.piMap`, `Papers.arxiv_2606_00505.piMap_mem_boundedSet`,
  `Papers.arxiv_2606_00505.piMap_zetaMap`,
  `Papers.arxiv_2606_00505.piMap_image_stageCylinder`

## Source correspondence

`main.tex` (`arXiv:2606.00505`), Section 5 (lines 591–627):
$\mathscr{C}_k(\mathcal{K}_{\lambda,f,M,B})$, unique determining words $U_1, \dots, U_k$,
$\pi_{\lambda,f,M,B}$, and $\pi_{\lambda,f,M,B} \circ \zeta_{\lambda,f,M,B} = \mathrm{id}$.

## Formalization Notes

None.
-/

public section

open Filter GenContFract Topology

namespace Papers.arxiv_2606_00505

/-! ### Free Prefixes, Positional Offsets, and Stage Cylinders -/

section StageCylinders

/-- Concatenation $U_1 U_2 \cdots U_k$ of the first `k` unexpanded stage blocks. -/
def freePrefix (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => freePrefix lam f M U k ++ U (k + 1)

/-- Definitional equation for `freePrefix`. -/
theorem freePrefix_def (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) (k : ℕ) :
    freePrefix lam f M U k = match k with
      | 0 => []
      | j + 1 => freePrefix lam f M U j ++ U (j + 1) := by
  cases k <;> rfl

/-- `freePrefix lam f M U 0 = []`. -/
@[simp, grind =]
theorem freePrefix_zero (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) :
    freePrefix lam f M U 0 = [] := by rfl

/-- Recurrence `freePrefix lam f M U (k + 1) = freePrefix lam f M U k ++ U (k + 1)`. -/
theorem freePrefix_succ (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) (k : ℕ) :
    freePrefix lam f M U (k + 1) = freePrefix lam f M U k ++ U (k + 1) := by rfl

/-- Length of `freePrefix lam f M U k` equals `freeStart lam f M (k + 1)`. -/
theorem freePrefix_length {lam : ℕ} {f : ℕ → ℕ} {M k : ℕ} {U : ℕ → List ℕ}
    (hU : ∀ i, 1 ≤ i → i ≤ k → (U i).length = stageG lam f M i) :
    (freePrefix lam f M U k).length = freeStart lam f M (k + 1) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [freePrefix_succ, List.length_append, ih (fun i hi1 hij ↦ hU i hi1 (by omega)),
      hU (j + 1) (by omega) le_rfl, freeStart_succ lam f M (k := j + 1) (by omega)]

/-- Bounds on entries of `freePrefix lam f M U k`. -/
theorem mem_freePrefix_bounds {lam : ℕ} {f : ℕ → ℕ} {M k B : ℕ} {U : ℕ → List ℕ}
    (hU : ∀ i, 1 ≤ i → i ≤ k → ∀ d ∈ U i, 1 ≤ d ∧ d ≤ B) :
    ∀ d ∈ freePrefix lam f M U k, 1 ≤ d ∧ d ≤ B := by
  induction k with
  | zero => simp
  | succ j ih =>
    intro d hd
    rw [freePrefix_succ, List.mem_append] at hd
    rcases hd with hd1 | hd2
    · exact ih (fun i hi1 hij ↦ hU i hi1 (by omega)) d hd1
    · exact hU (j + 1) (by omega) le_rfl d hd2

/-- Bounds on entries of `stagePrefix lam f M U k`. -/
theorem mem_stagePrefix_bounds {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} {M k B : ℕ}
    (hB : lam + 2 ≤ B) {U : ℕ → List ℕ}
    (hU : ∀ i, 1 ≤ i → i ≤ k → ∀ d ∈ U i, 1 ≤ d ∧ d ≤ B) :
    ∀ d ∈ stagePrefix lam f M U k, 1 ≤ d ∧ d ≤ B := by
  induction k with
  | zero => simp
  | succ j ih =>
    intro d hd
    rw [stagePrefix_succ, List.mem_append] at hd
    rcases hd with hd1 | hd2
    · exact ih (fun i hi1 hij ↦ hU i hi1 (by omega)) d hd1
    · exact mem_expandBlock_bounds hlam hB (hU (j + 1) (by omega) le_rfl) d hd2

/-- Congruence of `stagePrefix` up to stage `k`. -/
theorem stagePrefix_congr {lam : ℕ} {f : ℕ → ℕ} {M k : ℕ} {U V : ℕ → List ℕ}
    (hUV : ∀ i, 1 ≤ i → i ≤ k → U i = V i) :
    stagePrefix lam f M U k = stagePrefix lam f M V k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [stagePrefix_succ, stagePrefix_succ, ih (fun i hi1 hij ↦ hUV i hi1 (by omega)),
      hUV (j + 1) (by omega) le_rfl]

/-- Congruence of `freePrefix` up to stage `k`. -/
theorem freePrefix_congr {lam : ℕ} {f : ℕ → ℕ} {M k : ℕ} {U V : ℕ → List ℕ}
    (hUV : ∀ i, 1 ≤ i → i ≤ k → U i = V i) :
    freePrefix lam f M U k = freePrefix lam f M V k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [freePrefix_succ, freePrefix_succ, ih (fun i hi1 hij ↦ hUV i hi1 (by omega)),
      hUV (j + 1) (by omega) le_rfl]

/-- Positional index inside `expandBlock lam f M k U` holding `U[idx]`. -/
noncomputable def extractOffset (lam : ℕ) (f : ℕ → ℕ) (M k idx : ℕ) : ℕ :=
  let m := stageM lam f M k
  let p := stageP lam f M k
  if idx < p * m then (idx / m) * (m + 2) + idx % m
  else p * (m + 2) + (idx - p * m)

/-- Definitional equation for `extractOffset`. -/
theorem extractOffset_def (lam : ℕ) (f : ℕ → ℕ) (M k idx : ℕ) :
    extractOffset lam f M k idx =
      if idx < stageP lam f M k * stageM lam f M k then
        (idx / stageM lam f M k) * (stageM lam f M k + 2) + idx % stageM lam f M k
      else stageP lam f M k * (stageM lam f M k + 2) +
        (idx - stageP lam f M k * stageM lam f M k) := by rfl

/-- `extractOffset` lands strictly inside `stageL lam f M k`. -/
theorem extractOffset_lt_stageL {lam : ℕ} {f : ℕ → ℕ} {M k idx : ℕ}
    (hidx : idx < stageG lam f M k) :
    extractOffset lam f M k idx < stageL lam f M k := by
  have hsum : stageP lam f M k * stageM lam f M k + stageQ lam f M k = stageG lam f M k :=
    stageP_mul_stageM_add_stageQ lam f M k
  have hmul_eq : stageP lam f M k * (stageM lam f M k + 2) =
      stageP lam f M k * stageM lam f M k + 2 * stageP lam f M k := by ring
  have hL : stageL lam f M k =
      stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k + 1 +
        stageS lam f M k + 1 := by
    rw [stageL_def, stageD_def]; omega
  rw [extractOffset_def]
  split_ifs with hlt
  · have hm_pos : 0 < stageM lam f M k := by
      by_contra hm0
      have hm_eq : stageM lam f M k = 0 := by omega
      rw [hm_eq, mul_zero] at hlt
      omega
    have hdiv : idx / stageM lam f M k < stageP lam f M k :=
      (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt
    have hmod : idx % stageM lam f M k < stageM lam f M k := Nat.mod_lt idx hm_pos
    have hstep1 : (idx / stageM lam f M k) * (stageM lam f M k + 2) +
          idx % stageM lam f M k <
        (idx / stageM lam f M k + 1) * (stageM lam f M k + 2) := by
      have : (idx / stageM lam f M k + 1) * (stageM lam f M k + 2) =
          (idx / stageM lam f M k) * (stageM lam f M k + 2) + (stageM lam f M k + 2) := by ring
      omega
    have hstep2 : (idx / stageM lam f M k + 1) * (stageM lam f M k + 2) ≤
        stageP lam f M k * (stageM lam f M k + 2) := Nat.mul_le_mul_right _ hdiv
    omega
  · omega

/-- Reading `expandBlock lam f M k U` at `extractOffset lam f M k idx` recovers `U[idx]`. -/
theorem expandBlock_getElem_extractOffset {lam : ℕ} {f : ℕ → ℕ} {M k idx : ℕ} {U : List ℕ}
    (hU : U.length = stageG lam f M k) (hidx : idx < stageG lam f M k) :
    (expandBlock lam f M k U)[extractOffset lam f M k idx]'(by
        rw [expandBlock_length hU]; exact extractOffset_lt_stageL hidx) =
      U[idx]'(by rw [hU]; exact hidx) := by
  have hsum : stageP lam f M k * stageM lam f M k + stageQ lam f M k = stageG lam f M k :=
    stageP_mul_stageM_add_stageQ lam f M k
  rw [expandBlock_getElem hU (extractOffset_lt_stageL hidx)]
  by_cases hlt : idx < stageP lam f M k * stageM lam f M k
  · have hm_pos : 0 < stageM lam f M k := by
      by_contra hm0
      have hm_eq : stageM lam f M k = 0 := by omega
      rw [hm_eq, mul_zero] at hlt
      omega
    have hr_eq : extractOffset lam f M k idx =
        (idx / stageM lam f M k) * (stageM lam f M k + 2) + idx % stageM lam f M k := by
      rw [extractOffset_def, ite_eq_left hlt]
    have hdiv : idx / stageM lam f M k < stageP lam f M k :=
      (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt
    have hmod_m : idx % stageM lam f M k < stageM lam f M k := Nat.mod_lt idx hm_pos
    have hr_lt : extractOffset lam f M k idx < stageP lam f M k * (stageM lam f M k + 2) := by
      rw [hr_eq]
      have h1 : (idx / stageM lam f M k + 1) * (stageM lam f M k + 2) =
          (idx / stageM lam f M k) * (stageM lam f M k + 2) + (stageM lam f M k + 2) := by ring
      have h2 : (idx / stageM lam f M k + 1) * (stageM lam f M k + 2) ≤
          stageP lam f M k * (stageM lam f M k + 2) := Nat.mul_le_mul_right _ hdiv
      omega
    have hr_div : extractOffset lam f M k idx / (stageM lam f M k + 2) =
        idx / stageM lam f M k := by
      rw [hr_eq, mul_comm (idx / stageM lam f M k) (stageM lam f M k + 2),
        Nat.mul_add_div (by omega : 0 < stageM lam f M k + 2),
        Nat.div_eq_of_lt (show idx % stageM lam f M k < stageM lam f M k + 2 by omega),
        add_zero]
    have hr_mod : extractOffset lam f M k idx % (stageM lam f M k + 2) =
        idx % stageM lam f M k := by
      rw [hr_eq, mul_comm (idx / stageM lam f M k) (stageM lam f M k + 2),
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [dite_eq_left hr_lt, dite_eq_left (by rw [hr_mod]; exact hmod_m)]
    congr 1
    rw [hr_div, hr_mod]
    have hdm := Nat.div_add_mod idx (stageM lam f M k)
    linarith
  · have hr_eq : extractOffset lam f M k idx =
        stageP lam f M k * (stageM lam f M k + 2) +
          (idx - stageP lam f M k * stageM lam f M k) := by
      rw [extractOffset_def, ite_eq_right hlt]
    have hr1 : ¬ extractOffset lam f M k idx < stageP lam f M k * (stageM lam f M k + 2) := by
      rw [hr_eq]; omega
    have hr2 : extractOffset lam f M k idx <
        stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k := by
      rw [hr_eq]; omega
    rw [dite_eq_right hr1, dite_eq_left hr2]
    congr 1
    rw [hr_eq]
    omega

/-- Prefix preservation: `idx < retainedLen lam f M k t` implies `extractOffset lam f M k idx < t`.
-/
theorem extractOffset_lt_of_lt_retainedLen {lam : ℕ} {f : ℕ → ℕ} {M k t idx : ℕ}
    (hidx : idx < retainedLen lam f M k t) :
    extractOffset lam f M k idx < t := by
  have hsum : stageP lam f M k * stageM lam f M k + stageQ lam f M k = stageG lam f M k :=
    stageP_mul_stageM_add_stageQ lam f M k
  rw [retainedLen_def] at hidx
  by_cases ht1 : t < stageP lam f M k * (stageM lam f M k + 2)
  · rw [ite_eq_left ht1] at hidx
    have hm2_pos : 0 < stageM lam f M k + 2 := by omega
    have hj_lt : t / (stageM lam f M k + 2) < stageP lam f M k :=
      (Nat.div_lt_iff_lt_mul hm2_pos).mpr ht1
    have hmin_le : min (t % (stageM lam f M k + 2)) (stageM lam f M k) ≤ stageM lam f M k :=
      min_le_right _ _
    have hjm_le :
        (t / (stageM lam f M k + 2)) * stageM lam f M k +
            min (t % (stageM lam f M k + 2)) (stageM lam f M k) ≤
          stageP lam f M k * stageM lam f M k := by
      have h1 : (t / (stageM lam f M k + 2) + 1) * stageM lam f M k ≤
          stageP lam f M k * stageM lam f M k := Nat.mul_le_mul_right _ hj_lt
      have h2 : (t / (stageM lam f M k + 2) + 1) * stageM lam f M k =
          (t / (stageM lam f M k + 2)) * stageM lam f M k + stageM lam f M k := by ring
      omega
    have hidx_pm : idx < stageP lam f M k * stageM lam f M k := lt_of_lt_of_le hidx hjm_le
    have hm_pos : 0 < stageM lam f M k := by
      by_contra hm0
      have hm_eq : stageM lam f M k = 0 := by omega
      rw [hm_eq, mul_zero] at hidx_pm
      omega
    rw [extractOffset_def, ite_eq_left hidx_pm]
    have hdm_idx : stageM lam f M k * (idx / stageM lam f M k) + idx % stageM lam f M k = idx :=
      Nat.div_add_mod idx (stageM lam f M k)
    have hdm_t : (stageM lam f M k + 2) * (t / (stageM lam f M k + 2)) +
        t % (stageM lam f M k + 2) = t := Nat.div_add_mod t (stageM lam f M k + 2)
    rw [mul_comm (stageM lam f M k)] at hdm_idx
    rw [mul_comm (stageM lam f M k + 2)] at hdm_t
    have hdiv_le : idx / stageM lam f M k ≤ t / (stageM lam f M k + 2) := by
      by_contra hgt
      have hge : t / (stageM lam f M k + 2) + 1 ≤ idx / stageM lam f M k := by omega
      have hmul : (t / (stageM lam f M k + 2) + 1) * stageM lam f M k ≤
          (idx / stageM lam f M k) * stageM lam f M k := Nat.mul_le_mul_right _ hge
      have hmul_eq : (t / (stageM lam f M k + 2) + 1) * stageM lam f M k =
          (t / (stageM lam f M k + 2)) * stageM lam f M k + stageM lam f M k := by ring
      omega
    rcases eq_or_lt_of_le hdiv_le with hjeq | hjlt
    · rw [hjeq] at hdm_idx ⊢
      have hmin_l : min (t % (stageM lam f M k + 2)) (stageM lam f M k) ≤
          t % (stageM lam f M k + 2) := min_le_left _ _
      omega
    · have hmod : idx % stageM lam f M k < stageM lam f M k := Nat.mod_lt idx hm_pos
      have h1 : (idx / stageM lam f M k + 1) * (stageM lam f M k + 2) ≤
          (t / (stageM lam f M k + 2)) * (stageM lam f M k + 2) :=
        Nat.mul_le_mul_right _ hjlt
      have h2 : (idx / stageM lam f M k + 1) * (stageM lam f M k + 2) =
          (idx / stageM lam f M k) * (stageM lam f M k + 2) + (stageM lam f M k + 2) := by ring
      omega
  · rw [ite_eq_right ht1] at hidx
    by_cases hpm : idx < stageP lam f M k * stageM lam f M k
    · have hm_pos : 0 < stageM lam f M k := by
        by_contra hm0
        have hm_eq : stageM lam f M k = 0 := by omega
        rw [hm_eq, mul_zero] at hpm
        omega
      have hdiv : idx / stageM lam f M k < stageP lam f M k :=
        (Nat.div_lt_iff_lt_mul hm_pos).mpr hpm
      have hmod : idx % stageM lam f M k < stageM lam f M k := Nat.mod_lt idx hm_pos
      have h1 : (idx / stageM lam f M k + 1) * (stageM lam f M k + 2) ≤
          stageP lam f M k * (stageM lam f M k + 2) := Nat.mul_le_mul_right _ hdiv
      have h2 : (idx / stageM lam f M k + 1) * (stageM lam f M k + 2) =
          (idx / stageM lam f M k) * (stageM lam f M k + 2) + (stageM lam f M k + 2) := by ring
      rw [extractOffset_def, ite_eq_left hpm]
      omega
    · rw [extractOffset_def, ite_eq_right hpm]
      have hle_left : idx <
          stageP lam f M k * stageM lam f M k +
            (t - stageP lam f M k * (stageM lam f M k + 2)) :=
        lt_of_lt_of_le hidx (min_le_left _ _)
      omega

/-- Stage-$k$ cylinder family $\mathscr{C}_k(\mathcal{K}_{\lambda,f,M,B})$ (`main.tex:593–597`). -/
noncomputable def stageCylinders (lam : ℕ) (f : ℕ → ℕ) (M B k : ℕ) : Set (Set ℝ) :=
  {J : Set ℝ | ∃ U : ℕ → List ℕ,
    (∀ i, 1 ≤ i → i ≤ k → (U i).length = stageG lam f M i ∧ ∀ d ∈ U i, 1 ≤ d ∧ d ≤ B) ∧
    J = wordCyl (stagePrefix lam f M U k) ∩ cantorSet lam f M B}

/-- Definitional equation for `stageCylinders`. -/
theorem stageCylinders_def (lam : ℕ) (f : ℕ → ℕ) (M B k : ℕ) :
    stageCylinders lam f M B k =
      {J : Set ℝ | ∃ U : ℕ → List ℕ,
        (∀ i, 1 ≤ i → i ≤ k → (U i).length = stageG lam f M i ∧ ∀ d ∈ U i, 1 ≤ d ∧ d ≤ B) ∧
        J = wordCyl (stagePrefix lam f M U k) ∩ cantorSet lam f M B} := by rfl

/-- Membership characterization for `stageCylinders`. -/
@[simp, grind =]
theorem mem_stageCylinders_iff {lam : ℕ} {f : ℕ → ℕ} {M B k : ℕ} {J : Set ℝ} :
    J ∈ stageCylinders lam f M B k ↔
      ∃ U : ℕ → List ℕ,
        (∀ i, 1 ≤ i → i ≤ k → (U i).length = stageG lam f M i ∧ ∀ d ∈ U i, 1 ≤ d ∧ d ≤ B) ∧
        J = wordCyl (stagePrefix lam f M U k) ∩ cantorSet lam f M B := by
  exact Iff.rfl

/-- `stageCylinders lam f M B k` is nonempty whenever `1 ≤ B`. -/
theorem stageCylinders_nonempty (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) {B : ℕ} (hB : 1 ≤ B) (k : ℕ) :
    (stageCylinders lam f M B k).Nonempty := by
  refine ⟨_, fun i ↦ List.replicate (stageG lam f M i) 1, fun i _ _ ↦ ⟨by simp, fun d hd ↦ ?_⟩,
    rfl⟩
  rcases List.mem_replicate.mp hd with ⟨_, rfl⟩
  exact ⟨le_rfl, hB⟩

/-- `stageCylinders lam f M B k` is finite. -/
theorem stageCylinders_finite (lam : ℕ) (f : ℕ → ℕ) (M B k : ℕ) :
    (stageCylinders lam f M B k).Finite := by
  classical
  let Code := (i : Fin k) → Fin (stageG lam f M (i.1 + 1)) → Fin (B + 1)
  let decode : Code → ℕ → List ℕ := fun c j ↦ match j with
    | 0 => []
    | m + 1 =>
      if hm : m < k then
        List.ofFn fun idx : Fin (stageG lam f M (m + 1)) ↦ (c ⟨m, hm⟩ idx).1
      else []
  let cylOf : Code → Set ℝ := fun c ↦
    wordCyl (stagePrefix lam f M (decode c) k) ∩ cantorSet lam f M B
  refine (Set.finite_range cylOf).subset ?_
  intro J hJ
  rw [mem_stageCylinders_iff] at hJ
  rcases hJ with ⟨U, hU, rfl⟩
  let c : Code := fun i idx ↦
    let len_eq : (U (i.1 + 1)).length = stageG lam f M (i.1 + 1) :=
      (hU (i.1 + 1) (by omega) (by omega)).1
    let d := (U (i.1 + 1))[idx.1]'(by rw [len_eq]; exact idx.2)
    ⟨d, by
      have hd := (hU (i.1 + 1) (by omega) (by omega)).2 d (List.getElem_mem _)
      omega⟩
  refine ⟨c, ?_⟩
  change wordCyl (stagePrefix lam f M (decode c) k) ∩ cantorSet lam f M B =
    wordCyl (stagePrefix lam f M U k) ∩ cantorSet lam f M B
  congr 2
  refine stagePrefix_congr fun i hi1 hik ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hm : m < k := by omega
  dsimp only [decode]
  rw [dite_eq_left hm]
  apply List.ext_getElem
  · simp [(hU (m + 1) hi1 hik).1]
  · intro idx h1 h2
    have hidx : idx < stageG lam f M (m + 1) := by simpa using h1
    simp only [List.getElem_ofFn, c]

/-- Partition $\mathcal{K}_{\lambda,f,M,B} = \bigcup_{J \in \mathscr{C}_k} J$. -/
theorem cantorSet_eq_sUnion_stageCylinders {lam : ℕ} (hlam : 1 ≤ lam) (f : ℕ → ℕ) (M : ℕ)
    {B : ℕ} (hB : lam + 2 ≤ B) (k : ℕ) :
    cantorSet lam f M B = ⋃₀ stageCylinders lam f M B k := by
  ext x
  constructor
  · intro hx
    rw [mem_cantorSet_iff] at hx
    rcases hx with ⟨U, hU, rfl⟩
    refine ⟨wordCyl (stagePrefix lam f M U k) ∩ cantorSet lam f M B,
      ⟨U, fun i hi _ ↦ hU i hi, rfl⟩, ?_, mem_cantorSet_iff.mpr ⟨U, hU, rfl⟩⟩
    have hpos : ∀ n, 1 ≤ n → 1 ≤ expandSeq lam f M U n :=
      fun n hn ↦ (expandSeq_bounds hlam hB hU hn).1
    have hpre_pos : ∀ d ∈ stagePrefix lam f M U k, 1 ≤ d :=
      fun d hd ↦ (mem_stagePrefix_bounds hlam hB (fun i hi _ ↦ (hU i hi).2) d hd).1
    have hx01 : infEvalInt 0 (expandSeq lam f M U) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(infEvalInt_zero_pos hpos).le, infEvalInt_zero_lt_one hpos⟩
    have hx_irr : Irrational (infEvalInt 0 (expandSeq lam f M U)) :=
      irrational_infEvalInt 0 hpos
    rw [mem_wordCyl_iff_of_irrational hpre_pos hx01 hx_irr]
    intro i hi
    have hi_T : i < stageT lam f M k - 1 := by
      rwa [stagePrefix_length (fun j hj ↦ (hU j hj).1) k] at hi
    rw [cfDigit_infEvalInt_zero hpos (by omega),
      stagePrefix_getElem (fun j hj ↦ (hU j hj).1) k hi_T]
  · intro hx
    rcases Set.mem_sUnion.mp hx with ⟨J, hJ, hxJ⟩
    rw [mem_stageCylinders_iff] at hJ
    rcases hJ with ⟨U, _, rfl⟩
    exact hxJ.2

private lemma list_getElem_of_eq {l₁ l₂ : List ℕ} (heq : l₁ = l₂) {i : ℕ}
    (h1 : i < l₁.length) (h2 : i < l₂.length) :
    l₁[i]'h1 = l₂[i]'h2 := by
  subst heq; rfl

/-- Uniqueness of the words `U 1, …, U k` determining a stage-`k` cylinder `J`. -/
theorem stageCylinders_unique {lam : ℕ} (hlam : 1 ≤ lam) (f : ℕ → ℕ) (M : ℕ) {B : ℕ}
    (hB : lam + 2 ≤ B) {k : ℕ} {U₁ U₂ : ℕ → List ℕ}
    (hU₁ : ∀ i, 1 ≤ i → i ≤ k → (U₁ i).length = stageG lam f M i ∧ ∀ d ∈ U₁ i, 1 ≤ d ∧ d ≤ B)
    (hU₂ : ∀ i, 1 ≤ i → i ≤ k → (U₂ i).length = stageG lam f M i ∧ ∀ d ∈ U₂ i, 1 ≤ d ∧ d ≤ B)
    (hJ : wordCyl (stagePrefix lam f M U₁ k) ∩ cantorSet lam f M B =
      wordCyl (stagePrefix lam f M U₂ k) ∩ cantorSet lam f M B) :
    ∀ i, 1 ≤ i → i ≤ k → U₁ i = U₂ i := by
  let Uext : ℕ → List ℕ := fun i ↦
    if i ≤ k then U₁ i else List.replicate (stageG lam f M i) 1
  have hUext : ∀ i, 1 ≤ i → (Uext i).length = stageG lam f M i ∧ ∀ d ∈ Uext i, 1 ≤ d ∧ d ≤ B := by
    intro i hi
    by_cases hik : i ≤ k
    · simpa [Uext, hik] using hU₁ i hi hik
    · refine ⟨by simp [Uext, hik], fun d hd ↦ ?_⟩
      simp only [Uext, hik, ↓reduceIte, List.mem_replicate, ne_eq] at hd
      rcases hd with ⟨_, rfl⟩
      omega
  let x : ℝ := infEvalInt 0 (expandSeq lam f M Uext)
  have hxK : x ∈ cantorSet lam f M B := mem_cantorSet_iff.mpr ⟨Uext, hUext, rfl⟩
  have hpos : ∀ n, 1 ≤ n → 1 ≤ expandSeq lam f M Uext n :=
    fun n hn ↦ (expandSeq_bounds hlam hB hUext hn).1
  have hx01 : x ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(infEvalInt_zero_pos hpos).le, infEvalInt_zero_lt_one hpos⟩
  have hx_irr : Irrational x := irrational_infEvalInt 0 hpos
  have hpre_eq1 : stagePrefix lam f M Uext k = stagePrefix lam f M U₁ k :=
    stagePrefix_congr fun i _ hik ↦ by simp [Uext, hik]
  have hpre_len1 : (stagePrefix lam f M U₁ k).length = stageT lam f M k - 1 := by
    rw [← hpre_eq1, stagePrefix_length (fun j hj ↦ (hUext j hj).1) k]
  let Uext2 : ℕ → List ℕ := fun j ↦
    if j ≤ k then U₂ j else List.replicate (stageG lam f M j) 1
  have hUext2 : ∀ j, 1 ≤ j → (Uext2 j).length = stageG lam f M j := fun j hj ↦ by
    dsimp only [Uext2]
    split_ifs with hjk
    · exact (hU₂ j hj hjk).1
    · simp
  have hpre_eq2 : stagePrefix lam f M Uext2 k = stagePrefix lam f M U₂ k :=
    stagePrefix_congr fun j _ hjk ↦ by simp [Uext2, hjk]
  have hpre_len2 : (stagePrefix lam f M U₂ k).length = stageT lam f M k - 1 := by
    rw [← hpre_eq2, stagePrefix_length hUext2 k]
  have hp1_pos : ∀ d ∈ stagePrefix lam f M U₁ k, 1 ≤ d :=
    fun d hd ↦ (mem_stagePrefix_bounds hlam hB (fun i hi1 hik ↦ (hU₁ i hi1 hik).2) d hd).1
  have hp2_pos : ∀ d ∈ stagePrefix lam f M U₂ k, 1 ≤ d :=
    fun d hd ↦ (mem_stagePrefix_bounds hlam hB (fun i hi1 hik ↦ (hU₂ i hi1 hik).2) d hd).1
  have hx1 : x ∈ wordCyl (stagePrefix lam f M U₁ k) ∩ cantorSet lam f M B := by
    refine ⟨?_, hxK⟩
    rw [mem_wordCyl_iff_of_irrational hp1_pos hx01 hx_irr]
    intro i hi
    have hi_T : i < stageT lam f M k - 1 := by omega
    rw [cfDigit_infEvalInt_zero hpos (by omega),
      ← stagePrefix_getElem (fun j hj ↦ (hUext j hj).1) k hi_T]
    exact list_getElem_of_eq hpre_eq1 _ hi
  have hx2 : x ∈ wordCyl (stagePrefix lam f M U₂ k) := by
    rw [hJ] at hx1; exact hx1.1
  have hx2_dig := (mem_wordCyl_iff_of_irrational hp2_pos hx01 hx_irr).mp hx2
  have hpre12 : stagePrefix lam f M U₁ k = stagePrefix lam f M U₂ k := by
    apply List.ext_getElem (by omega)
    intro i h1 h2
    have hi_T : i < stageT lam f M k - 1 := by omega
    have h_l : (stagePrefix lam f M U₁ k)[i] = expandSeq lam f M Uext (i + 1) := by
      rw [← stagePrefix_getElem (fun j hj ↦ (hUext j hj).1) k hi_T]
      exact list_getElem_of_eq hpre_eq1.symm _ _
    have h_r : (stagePrefix lam f M U₂ k)[i] = expandSeq lam f M Uext (i + 1) := by
      rw [← hx2_dig i h2, cfDigit_infEvalInt_zero hpos (by omega)]
    exact h_l.trans h_r.symm
  intro i hi1 hik
  apply List.ext_getElem
  · rw [(hU₁ i hi1 hik).1, (hU₂ i hi1 hik).1]
  · intro idx h1 h2
    have hidx : idx < stageG lam f M i := by rw [(hU₁ i hi1 hik).1] at h1; exact h1
    let r := extractOffset lam f M i idx
    have hr : r < stageL lam f M i := extractOffset_lt_stageL hidx
    let pos := stageT lam f M (i - 1) - 1 + r
    have hti1 : 1 ≤ stageT lam f M (i - 1) := one_le_stageT lam f M (i - 1)
    have hti : stageT lam f M i ≤ stageT lam f M k :=
      (stageT_strictMono lam f M).monotone hik
    have hT_eq : stageT lam f M i = stageT lam f M (i - 1) + stageL lam f M i :=
      stageT_eq_prev_add_stageL lam f M hi1
    have hpos_lt : pos < stageT lam f M k - 1 := by omega
    have heq_left : (stagePrefix lam f M U₁ k)[pos]'(by omega) = (U₁ i)[idx]'h1 := by
      have h_a : (stagePrefix lam f M U₁ k)[pos]'(by omega) =
          (stagePrefix lam f M Uext k)[pos]'(by
            rw [stagePrefix_length (fun j hj ↦ (hUext j hj).1) k]; exact hpos_lt) :=
        list_getElem_of_eq hpre_eq1.symm _ _
      rw [h_a, stagePrefix_getElem (fun j hj ↦ (hUext j hj).1) k hpos_lt,
        show pos + 1 = stageT lam f M (i - 1) + r by omega,
        expandSeq_stage_apply hi1 (hUext i hi1).1 hr]
      have hUi : Uext i = U₁ i := by simp [Uext, hik]
      have h_b := list_getElem_of_eq (congrArg (expandBlock lam f M i) hUi)
        (by rw [expandBlock_length (hUext i hi1).1]; exact hr)
        (by rw [expandBlock_length (hU₁ i hi1 hik).1]; exact hr)
      exact h_b.trans (expandBlock_getElem_extractOffset (hU₁ i hi1 hik).1 hidx)
    have heq_right : (stagePrefix lam f M U₂ k)[pos]'(by omega) = (U₂ i)[idx]'h2 := by
      have h_a : (stagePrefix lam f M U₂ k)[pos]'(by omega) =
          (stagePrefix lam f M Uext2 k)[pos]'(by
            rw [stagePrefix_length hUext2 k]; exact hpos_lt) :=
        list_getElem_of_eq hpre_eq2.symm _ _
      rw [h_a, stagePrefix_getElem hUext2 k hpos_lt,
        show pos + 1 = stageT lam f M (i - 1) + r by omega,
        expandSeq_stage_apply hi1 (hUext2 i hi1) hr]
      have hUi : Uext2 i = U₂ i := by simp [Uext2, hik]
      have h_b := list_getElem_of_eq (congrArg (expandBlock lam f M i) hUi)
        (by rw [expandBlock_length (hUext2 i hi1)]; exact hr)
        (by rw [expandBlock_length (hU₂ i hi1 hik).1]; exact hr)
      exact h_b.trans (expandBlock_getElem_extractOffset (hU₂ i hi1 hik).1 hidx)
    have hget : (stagePrefix lam f M U₁ k)[pos]'(by omega) =
        (stagePrefix lam f M U₂ k)[pos]'(by omega) :=
      list_getElem_of_eq hpre12 _ _
    exact heq_left.symm.trans (hget.trans heq_right)

end StageCylinders

/-! ### Projection Map $\pi_{\lambda,f,M,B}$ -/

section ProjectionMap

private lemma exists_freeStart_ge {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) {M : ℕ}
    (hM : 1 ≤ M) (n : ℕ) : ∃ k, n ≤ freeStart lam f M k :=
  ⟨n + 1, (by omega : n ≤ (n + 1) - 1).trans (sub_one_le_freeStart hf hM (by omega))⟩

/-- Stage index `k ≥ 1` holding the `n`-th free partial quotient (`1 ≤ n`). -/
noncomputable def freeStageIndex (lam : ℕ) (f : ℕ → ℕ) (M n : ℕ) : ℕ :=
  sInf {k : ℕ | n ≤ freeStart lam f M k} - 1

/-- Definitional equation for `freeStageIndex`. -/
theorem freeStageIndex_def (lam : ℕ) (f : ℕ → ℕ) (M n : ℕ) :
    freeStageIndex lam f M n = sInf {k : ℕ | n ≤ freeStart lam f M k} - 1 := by rfl

/-- Specification of `freeStageIndex lam f M n` for `1 ≤ n`. -/
theorem freeStageIndex_spec {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) {M : ℕ}
    (hM : 1 ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    let k := freeStageIndex lam f M n
    1 ≤ k ∧ freeStart lam f M k < n ∧ n ≤ freeStart lam f M (k + 1) := by
  let S : Set ℕ := {k : ℕ | n ≤ freeStart lam f M k}
  have hex : S.Nonempty := exists_freeStart_ge hf hM n
  have hfind_ge : n ≤ freeStart lam f M (sInf S) := Nat.sInf_mem hex
  have hk2 : 2 ≤ sInf S := by
    by_contra hlt
    rcases show sInf S = 0 ∨ sInf S = 1 by omega with h0 | h1
    · have hz : freeStart lam f M 0 = 0 := by simp [freeStart_def]
      rw [h0, hz] at hfind_ge; omega
    · rw [h1, freeStart_one] at hfind_ge; omega
  have hmin : freeStart lam f M (sInf {k : ℕ | n ≤ freeStart lam f M k} - 1) < n :=
    Nat.lt_of_not_le (Nat.notMem_of_lt_sInf (Nat.sub_lt (by omega : 0 < sInf S) zero_lt_one))
  change 1 ≤ freeStageIndex lam f M n ∧
    freeStart lam f M (freeStageIndex lam f M n) < n ∧
    n ≤ freeStart lam f M (freeStageIndex lam f M n + 1)
  rw [freeStageIndex_def]
  refine ⟨by change 1 ≤ sInf S - 1; omega, hmin, ?_⟩
  change n ≤ freeStart lam f M (sInf S - 1 + 1)
  rwa [show sInf S - 1 + 1 = sInf S by omega]

/-- Uniqueness of `freeStageIndex` on `[freeStart k + 1, freeStart (k + 1)]`. -/
theorem freeStageIndex_eq_of_mem {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) {M : ℕ}
    (hM : 1 ≤ M) {n k : ℕ} (hk : 1 ≤ k)
    (hlo : freeStart lam f M k < n) (hhi : n ≤ freeStart lam f M (k + 1)) :
    freeStageIndex lam f M n = k := by
  have hn : 1 ≤ n := by omega
  obtain ⟨hk1, h1, h2⟩ := freeStageIndex_spec (lam := lam) hf hM hn
  set j := freeStageIndex lam f M n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : freeStart lam f M (j + 1) ≤ freeStart lam f M k := by
      rcases eq_or_lt_of_le (by omega : j + 1 ≤ k) with heq | hlt2
      · rw [heq]
      · exact (freeStart_strictMonoOn hf hM (by omega) hlt2).le
    omega
  · have hle : freeStart lam f M (k + 1) ≤ freeStart lam f M j := by
      rcases eq_or_lt_of_le (by omega : k + 1 ≤ j) with heq | hlt2
      · rw [heq]
      · exact (freeStart_strictMonoOn hf hM (by omega) hlt2).le
    omega

/-- Extracted `n`-th free partial quotient (`0` at `n = 0`, clamped at `≥ 1` for `n ≥ 1`). -/
noncomputable def extractDigit (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let k := freeStageIndex lam f M (m + 1)
    let idx := m - freeStart lam f M k
    max 1 (cfDigit x (stageT lam f M (k - 1) + extractOffset lam f M k idx))

/-- Definitional equation for `extractDigit`. -/
theorem extractDigit_def (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (x : ℝ) (n : ℕ) :
    extractDigit lam f M x n = match n with
      | 0 => 0
      | m + 1 =>
        let k := freeStageIndex lam f M (m + 1)
        let idx := m - freeStart lam f M k
        max 1 (cfDigit x (stageT lam f M (k - 1) + extractOffset lam f M k idx)) := by
  cases n <;> rfl

/-- `extractDigit lam f M x 0 = 0`. -/
@[simp, grind =]
theorem extractDigit_zero (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (x : ℝ) :
    extractDigit lam f M x 0 = 0 := by rfl

/-- For `1 ≤ n`, `1 ≤ extractDigit lam f M x n`. -/
theorem one_le_extractDigit (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ extractDigit lam f M x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [extractDigit_def]
  exact le_max_left _ _

/-- Projection map $\pi_{\lambda,f,M,B}$ deleting all inserted separators and prescribed runs. -/
noncomputable def piMap (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (x : ℝ) : ℝ :=
  infEvalInt 0 (extractDigit lam f M x)

/-- Definitional equation for `piMap`. -/
theorem piMap_def (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (x : ℝ) :
    piMap lam f M x = infEvalInt 0 (extractDigit lam f M x) := by rfl

/-- On any sequence of valid blocks `U` (`1 ≤ lam`, `lam + 2 ≤ B`), `extractDigit` recovers
`(U k)[idx]`. -/
theorem extractDigit_infEvalInt_expandSeq {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ}
    (hf : IsAdmissible f) {M B : ℕ} (hM : 1 ≤ M) (hB : lam + 2 ≤ B) {U : ℕ → List ℕ}
    (hU : ∀ k, 1 ≤ k → (U k).length = stageG lam f M k ∧ ∀ d ∈ U k, 1 ≤ d ∧ d ≤ B)
    {m : ℕ} :
    let k := freeStageIndex lam f M (m + 1)
    let idx := m - freeStart lam f M k
    ∃ (hidx : idx < (U k).length),
      extractDigit lam f M (infEvalInt 0 (expandSeq lam f M U)) (m + 1) = (U k)[idx]'hidx := by
  obtain ⟨hk1, hlo, hhi⟩ := freeStageIndex_spec (lam := lam) hf hM (n := m + 1) (by omega)
  set k := freeStageIndex lam f M (m + 1)
  set idx := m - freeStart lam f M k
  have hsucc := freeStart_succ lam f M hk1
  have hidx_lt : idx < stageG lam f M k := by omega
  have hidx_U : idx < (U k).length := by rw [(hU k hk1).1]; exact hidx_lt
  refine ⟨hidx_U, ?_⟩
  have hpos : ∀ n, 1 ≤ n → 1 ≤ expandSeq lam f M U n :=
    fun n hn ↦ (expandSeq_bounds hlam hB hU hn).1
  have hr : extractOffset lam f M k idx < stageL lam f M k :=
    extractOffset_lt_stageL hidx_lt
  have hd_eq : cfDigit (infEvalInt 0 (expandSeq lam f M U))
      (stageT lam f M (k - 1) + extractOffset lam f M k idx) = (U k)[idx]'hidx_U := by
    rw [cfDigit_infEvalInt_zero hpos (Nat.le_add_right_of_le (one_le_stageT _ _ _ _)),
      expandSeq_stage_apply hk1 (hU k hk1).1 hr,
      expandBlock_getElem_extractOffset (hU k hk1).1 hidx_lt]
  have hd_ge1 : 1 ≤ (U k)[idx]'hidx_U := ((hU k hk1).2 _ (List.getElem_mem hidx_U)).1
  rw [extractDigit_def]
  dsimp only
  rw [hd_eq, max_eq_right hd_ge1]

/-- For every `x ∈ cantorSet lam f M B`, `piMap lam f M x ∈ boundedSet B`. -/
theorem piMap_mem_boundedSet {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} (hf : IsAdmissible f)
    {M B : ℕ} (hM : 1 ≤ M) (hB : lam + 2 ≤ B) {x : ℝ} (hx : x ∈ cantorSet lam f M B) :
    piMap lam f M x ∈ boundedSet B := by
  rw [mem_cantorSet_iff] at hx
  rcases hx with ⟨U, hU, rfl⟩
  have hpos : ∀ n, 1 ≤ n → 1 ≤ extractDigit lam f M (infEvalInt 0 (expandSeq lam f M U)) n :=
    fun n hn ↦ one_le_extractDigit lam f M _ hn
  rw [piMap_def, mem_boundedSet_iff]
  refine ⟨⟨(infEvalInt_zero_pos hpos).le, infEvalInt_zero_lt_one hpos⟩,
    irrational_infEvalInt 0 hpos, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cfDigit_infEvalInt_zero hpos hn]
  obtain ⟨hidx, heq⟩ := extractDigit_infEvalInt_expandSeq hlam hf hM hB hU (m := m)
  rw [heq]
  have hk1 : 1 ≤ freeStageIndex lam f M (m + 1) :=
    (freeStageIndex_spec hf hM (n := m + 1) (by omega)).1
  exact (hU _ hk1).2 _ (List.getElem_mem hidx)

/-- Section identity
$\pi_{\lambda,f,M,B} \circ \zeta_{\lambda,f,M,B} = \mathrm{id}_{\mathcal{F}_B}$. -/
theorem piMap_zetaMap {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} (hf : IsAdmissible f)
    {M B : ℕ} (hM : 1 ≤ M) (hB : lam + 2 ≤ B) {y : ℝ} (hy : y ∈ boundedSet B) :
    piMap lam f M (zetaMap lam f M y) = y := by
  rw [mem_boundedSet_iff] at hy
  have hU : ∀ k, 1 ≤ k → (freeBlock lam f M (cfDigit y) k).length = stageG lam f M k ∧
      ∀ d ∈ freeBlock lam f M (cfDigit y) k, 1 ≤ d ∧ d ≤ B :=
    fun k hk ↦ ⟨freeBlock_length lam f M _ hk, mem_freeBlock_bounds hy.2.2 k⟩
  have hdig : ∀ n, 1 ≤ n → extractDigit lam f M (zetaMap lam f M y) n = cfDigit y n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [zetaMap_def]
    obtain ⟨hidx, heq⟩ := extractDigit_infEvalInt_expandSeq hlam hf hM hB hU (m := m)
    have hk1 : 1 ≤ freeStageIndex lam f M (m + 1) :=
      (freeStageIndex_spec hf hM (n := m + 1) (by omega)).1
    have hidx_lt : m - freeStart lam f M (freeStageIndex lam f M (m + 1)) <
        stageG lam f M (freeStageIndex lam f M (m + 1)) := by
      rwa [freeBlock_length lam f M _ hk1] at hidx
    rw [heq, freeBlock_getElem lam f M _ hk1 hidx_lt]
    congr 1
    have hle := (freeStageIndex_spec (lam := lam) hf hM (n := m + 1) (by omega)).2.1
    omega
  have hy_eval : y = infEvalInt 0 (cfDigit y) :=
    eq_infEvalInt_of_one_le_cfDigit hy.1 fun n hn ↦ (hy.2.2 n hn).1
  have hfin :
      finEvalInt 0 (extractDigit lam f M (zetaMap lam f M y)) = finEvalInt 0 (cfDigit y) := by
    ext n
    rw [finEvalInt_def, finEvalInt_def]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    rw [hdig (i + 1) (by omega)]
  rw [piMap_def, infEvalInt_def, hfin, ← infEvalInt_def, ← hy_eval]

/-- Membership criterion in a stage-`k₀` cylinder `wordCyl (stagePrefix U₀ k₀)`. -/
theorem mem_wordCyl_stagePrefix_iff {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} {M B : ℕ}
    (hB : lam + 2 ≤ B) {U U₀ : ℕ → List ℕ}
    (hU : ∀ k, 1 ≤ k → (U k).length = stageG lam f M k ∧ ∀ d ∈ U k, 1 ≤ d ∧ d ≤ B)
    {k₀ : ℕ}
    (hU₀ : ∀ i, 1 ≤ i → i ≤ k₀ → (U₀ i).length = stageG lam f M i ∧ ∀ d ∈ U₀ i, 1 ≤ d ∧ d ≤ B) :
    infEvalInt 0 (expandSeq lam f M U) ∈ wordCyl (stagePrefix lam f M U₀ k₀) ↔
      ∀ i, 1 ≤ i → i ≤ k₀ → U i = U₀ i := by
  have hpos : ∀ n, 1 ≤ n → 1 ≤ expandSeq lam f M U n :=
    fun n hn ↦ (expandSeq_bounds hlam hB hU hn).1
  have hx01 : infEvalInt 0 (expandSeq lam f M U) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(infEvalInt_zero_pos hpos).le, infEvalInt_zero_lt_one hpos⟩
  have hx_irr : Irrational (infEvalInt 0 (expandSeq lam f M U)) :=
    irrational_infEvalInt 0 hpos
  let U₀ext : ℕ → List ℕ := fun i ↦ if i ≤ k₀ then U₀ i else List.replicate (stageG lam f M i) 1
  have hU₀ext : ∀ i, 1 ≤ i →
      (U₀ext i).length = stageG lam f M i ∧ ∀ d ∈ U₀ext i, 1 ≤ d ∧ d ≤ B := by
    intro i hi
    by_cases hik : i ≤ k₀
    · simpa [U₀ext, hik] using hU₀ i hi hik
    · refine ⟨by simp [U₀ext, hik], fun d hd ↦ ?_⟩
      simp only [U₀ext, hik, ↓reduceIte, List.mem_replicate, ne_eq] at hd
      rcases hd with ⟨_, rfl⟩
      omega
  have hpre_eq : stagePrefix lam f M U₀ext k₀ = stagePrefix lam f M U₀ k₀ :=
    stagePrefix_congr fun i _ hik ↦ by simp [U₀ext, hik]
  have hpre_pos : ∀ d ∈ stagePrefix lam f M U₀ k₀, 1 ≤ d :=
    fun d hd ↦ (mem_stagePrefix_bounds hlam hB (fun i hi1 hik ↦ (hU₀ i hi1 hik).2) d hd).1
  have hpre_len : (stagePrefix lam f M U₀ k₀).length = stageT lam f M k₀ - 1 := by
    rw [← hpre_eq, stagePrefix_length (fun j hj ↦ (hU₀ext j hj).1) k₀]
  rw [mem_wordCyl_iff_of_irrational hpre_pos hx01 hx_irr]
  constructor
  · intro hdig i hi1 hik
    apply List.ext_getElem
    · rw [(hU i hi1).1, (hU₀ i hi1 hik).1]
    · intro idx h1 h2
      have hidx : idx < stageG lam f M i := by rw [(hU i hi1).1] at h1; exact h1
      let r := extractOffset lam f M i idx
      have hr : r < stageL lam f M i := extractOffset_lt_stageL hidx
      let pos := stageT lam f M (i - 1) - 1 + r
      have hti1 : 1 ≤ stageT lam f M (i - 1) := one_le_stageT lam f M (i - 1)
      have hti : stageT lam f M i ≤ stageT lam f M k₀ :=
        (stageT_strictMono lam f M).monotone hik
      have hT_eq : stageT lam f M i = stageT lam f M (i - 1) + stageL lam f M i :=
        stageT_eq_prev_add_stageL lam f M hi1
      have hpos_lt : pos < (stagePrefix lam f M U₀ k₀).length := by omega
      have h_l : cfDigit (infEvalInt 0 (expandSeq lam f M U)) (pos + 1) = (U i)[idx]'h1 := by
        rw [cfDigit_infEvalInt_zero hpos (by omega),
          show pos + 1 = stageT lam f M (i - 1) + r by omega,
          expandSeq_stage_apply hi1 (hU i hi1).1 hr]
        exact expandBlock_getElem_extractOffset (hU i hi1).1 hidx
      have h_r : (stagePrefix lam f M U₀ k₀)[pos]'hpos_lt = (U₀ i)[idx]'h2 := by
        have h_a := list_getElem_of_eq hpre_eq.symm hpos_lt
          (by rw [stagePrefix_length (fun j hj ↦ (hU₀ext j hj).1) k₀]; omega)
        rw [h_a, stagePrefix_getElem (fun j hj ↦ (hU₀ext j hj).1) k₀ (by omega),
          show pos + 1 = stageT lam f M (i - 1) + r by omega,
          expandSeq_stage_apply hi1 (hU₀ext i hi1).1 hr]
        have hUi : U₀ext i = U₀ i := by simp [U₀ext, hik]
        have h_b := list_getElem_of_eq (congrArg (expandBlock lam f M i) hUi)
          (by rw [expandBlock_length (hU₀ext i hi1).1]; exact hr)
          (by rw [expandBlock_length (hU₀ i hi1 hik).1]; exact hr)
        exact h_b.trans (expandBlock_getElem_extractOffset (hU₀ i hi1 hik).1 hidx)
      exact h_l.symm.trans ((hdig pos hpos_lt).trans h_r)
  · intro heq i hi
    have hi_T : i < stageT lam f M k₀ - 1 := by rwa [hpre_len] at hi
    rw [cfDigit_infEvalInt_zero hpos (by omega),
      ← stagePrefix_getElem (fun j hj ↦ (hU j hj).1) k₀ hi_T]
    exact list_getElem_of_eq (stagePrefix_congr heq) _ hi

/-- Image identity $\pi_{\lambda,f,M,B}(J) = \mathcal{I}(U_1 \cdots U_{k_0}) \cap \mathcal{F}_B$
showing surjectivity of $\pi_{\lambda,f,M,B}|_J$. -/
theorem piMap_image_stageCylinder {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ}
    (hf : IsAdmissible f) {M B : ℕ} (hM : 1 ≤ M) (hB : lam + 2 ≤ B) {k₀ : ℕ} {U₀ : ℕ → List ℕ}
    (hU₀ : ∀ i, 1 ≤ i → i ≤ k₀ → (U₀ i).length = stageG lam f M i ∧ ∀ d ∈ U₀ i, 1 ≤ d ∧ d ≤ B) :
    piMap lam f M '' (wordCyl (stagePrefix lam f M U₀ k₀) ∩ cantorSet lam f M B) =
      wordCyl (freePrefix lam f M U₀ k₀) ∩ boundedSet B := by
  have hfp_pos : ∀ d ∈ freePrefix lam f M U₀ k₀, 1 ≤ d :=
    fun d hd ↦ (mem_freePrefix_bounds (fun i hi1 hik ↦ (hU₀ i hi1 hik).2) d hd).1
  have hfp_len : (freePrefix lam f M U₀ k₀).length = freeStart lam f M (k₀ + 1) :=
    freePrefix_length fun i hi1 hik ↦ (hU₀ i hi1 hik).1
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨hx_cyl, hx_K⟩, rfl⟩
    refine ⟨?_, piMap_mem_boundedSet hlam hf hM hB hx_K⟩
    rw [mem_cantorSet_iff] at hx_K
    rcases hx_K with ⟨U, hU, rfl⟩
    have hmatch : ∀ i, 1 ≤ i → i ≤ k₀ → U i = U₀ i :=
      (mem_wordCyl_stagePrefix_iff hlam hB hU hU₀).mp hx_cyl
    have hpos : ∀ n, 1 ≤ n → 1 ≤ extractDigit lam f M (infEvalInt 0 (expandSeq lam f M U)) n :=
      fun n hn ↦ one_le_extractDigit lam f M _ hn
    have hpi01 : piMap lam f M (infEvalInt 0 (expandSeq lam f M U)) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(infEvalInt_zero_pos hpos).le, infEvalInt_zero_lt_one hpos⟩
    have hpi_irr : Irrational (piMap lam f M (infEvalInt 0 (expandSeq lam f M U))) :=
      irrational_infEvalInt 0 hpos
    rw [mem_wordCyl_iff_of_irrational hfp_pos hpi01 hpi_irr]
    intro i hi
    have hi_fs : i < freeStart lam f M (k₀ + 1) := by rwa [hfp_len] at hi
    rw [piMap_def, cfDigit_infEvalInt_zero hpos (by omega)]
    obtain ⟨hidx, heq⟩ := extractDigit_infEvalInt_expandSeq hlam hf hM hB hU (m := i)
    rw [heq]
    set k := freeStageIndex lam f M (i + 1)
    set idx := i - freeStart lam f M k
    obtain ⟨hk1, hlo, hhi⟩ := freeStageIndex_spec (lam := lam) hf hM (n := i + 1) (by omega)
    have hk_le : k ≤ k₀ := by
      by_contra hgt
      have hk1' : k₀ + 1 ≤ k := by omega
      have hle : freeStart lam f M (k₀ + 1) ≤ freeStart lam f M k := by
        rcases eq_or_lt_of_le hk1' with heq_k | hlt_k
        · rw [heq_k]
        · exact (freeStart_strictMonoOn hf hM (by omega) hlt_k).le
      have hlo' : freeStart lam f M k < i + 1 := hlo
      omega
    have hfp_eq : freePrefix lam f M U₀ k₀ = freePrefix lam f M U k₀ :=
      freePrefix_congr fun j hj1 hjk ↦ (hmatch j hj1 hjk).symm
    have hget : ∀ (r : ℕ) (hr_le : r ≤ k₀) (hi_r : i < freeStart lam f M (r + 1)),
        (freePrefix lam f M U r)[i]'(by
          rw [freePrefix_length fun j hj1 _ ↦ (hU j hj1).1]; exact hi_r) =
          (U k)[idx]'hidx := by
      intro r hr_le hi_r
      induction r with
      | zero => simp at hi_r
      | succ s ih =>
        have hlen_s : (freePrefix lam f M U s).length = freeStart lam f M (s + 1) :=
          freePrefix_length fun j hj1 _ ↦ (hU j hj1).1
        simp only [freePrefix_succ]
        by_cases his : i < freeStart lam f M (s + 1)
        · rw [List.getElem_append_left (by rw [hlen_s]; exact his)]
          exact ih (by omega) his
        · rw [List.getElem_append_right (by rw [hlen_s]; omega)]
          have hk_eq : k = s + 1 :=
            freeStageIndex_eq_of_mem hf hM (by omega) (by omega) (by omega)
          have hsub_eq : i - (freePrefix lam f M U s).length = idx := by
            rw [hlen_s]; simp only [idx, hk_eq]
          have h1 : idx < (U (s + 1)).length := by
            rw [(hU (s + 1) (by omega)).1, ← hk_eq, ← (hU k hk1).1]; exact hidx
          have h_step := list_getElem_of_eq (congrArg U hk_eq.symm) h1 hidx
          rw [← h_step]
          congr 1
    have h_l : (freePrefix lam f M U₀ k₀)[i]'hi = (freePrefix lam f M U k₀)[i]'(by
        rw [← hfp_eq]; exact hi) :=
      list_getElem_of_eq hfp_eq _ _
    rw [h_l, hget k₀ le_rfl hi_fs]
  · intro y ⟨hy_cyl, hy_mem⟩
    refine ⟨zetaMap lam f M y, ⟨?_, zetaMap_mem_cantorSet lam f M hy_mem⟩,
      piMap_zetaMap hlam hf hM hB hy_mem⟩
    have hy_mem' := (mem_boundedSet_iff.mp hy_mem)
    have hy_dig := (mem_wordCyl_iff_of_irrational hfp_pos hy_mem'.1 hy_mem'.2.1).mp hy_cyl
    have hfb : ∀ k, 1 ≤ k → (freeBlock lam f M (cfDigit y) k).length = stageG lam f M k ∧
        ∀ d ∈ freeBlock lam f M (cfDigit y) k, 1 ≤ d ∧ d ≤ B :=
      fun k hk ↦ ⟨freeBlock_length lam f M _ hk, mem_freeBlock_bounds hy_mem'.2.2 k⟩
    rw [zetaMap_def, mem_wordCyl_stagePrefix_iff hlam hB hfb hU₀]
    intro i hi1 hik
    apply List.ext_getElem
    · rw [freeBlock_length lam f M _ hi1, (hU₀ i hi1 hik).1]
    · intro idx h1 h2
      have hidx : idx < stageG lam f M i := by rw [freeBlock_length lam f M _ hi1] at h1; exact h1
      rw [freeBlock_getElem lam f M _ hi1 hidx]
      have hpos_i : freeStart lam f M i + idx < freeStart lam f M (i + 1) := by
        rw [freeStart_succ lam f M hi1]; omega
      have hfs_mono : freeStart lam f M (i + 1) ≤ freeStart lam f M (k₀ + 1) := by
        rcases eq_or_lt_of_le (show i + 1 ≤ k₀ + 1 by omega) with heq | hlt
        · rw [heq]
        · exact (freeStart_strictMonoOn hf hM (by omega) hlt).le
      have hpos_lt : freeStart lam f M i + idx < (freePrefix lam f M U₀ k₀).length := by
        rw [hfp_len]; omega
      rw [hy_dig (freeStart lam f M i + idx) hpos_lt]
      have hget : ∀ (r : ℕ) (hir : i ≤ r) (hrk : r ≤ k₀),
          (freePrefix lam f M U₀ r)[freeStart lam f M i + idx]'(by
            rw [freePrefix_length fun j hj1 hjr ↦ (hU₀ j hj1 (hjr.trans hrk)).1]
            have hle_r : freeStart lam f M (i + 1) ≤ freeStart lam f M (r + 1) := by
              rcases eq_or_lt_of_le (show i + 1 ≤ r + 1 by omega) with heq | hlt
              · rw [heq]
              · exact (freeStart_strictMonoOn hf hM (by omega) hlt).le
            omega) = (U₀ i)[idx]'h2 := by
        intro r hir hrk
        induction r with
        | zero => omega
        | succ s ih =>
          have hlen_s : (freePrefix lam f M U₀ s).length = freeStart lam f M (s + 1) :=
            freePrefix_length fun j hj1 hjs ↦ (hU₀ j hj1 (by omega)).1
          rcases eq_or_lt_of_le hir with rfl | hlt_s
          · simp only [freePrefix_succ]
            rw [List.getElem_append_right (by rw [hlen_s]; omega)]
            congr 1; rw [hlen_s]; omega
          · simp only [freePrefix_succ]
            have hle_s : freeStart lam f M (i + 1) ≤ freeStart lam f M (s + 1) := by
              rcases eq_or_lt_of_le (show i + 1 ≤ s + 1 by omega) with heq | hlt2
              · rw [heq]
              · exact (freeStart_strictMonoOn hf hM (by omega) hlt2).le
            rw [List.getElem_append_left (by rw [hlen_s]; omega)]
            exact ih (by omega) (by omega)
      exact hget k₀ hik le_rfl

end ProjectionMap

end Papers.arxiv_2606_00505
