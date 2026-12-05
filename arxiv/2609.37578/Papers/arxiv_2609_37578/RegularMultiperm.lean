module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu,
   Shuche Wang, "Order-Optimal Systematic Permutation Codes for Correcting t Deletions",
   arXiv:2609.37578 (v1), https://arxiv.org/abs/2609.37578. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37578.Basic
public import Papers.arxiv_2609_37578.InnerPID
public import Papers.arxiv_2609_37578.InnerSID
public import Papers.arxiv_2609_37578.OuterChannel
public import Papers.arxiv_2609_37578.OuterCode
public import Papers.arxiv_2609_37578.SystematicPID
public import Papers.arxiv_2609_37578.SystematicSID
public import Papers.arxiv_2609_37578.MultipermBase
public import Papers.arxiv_2609_37578.MultipermInner
public import Papers.arxiv_2609_37578.MultipermChannel
public import Papers.arxiv_2609_37578.MultipermSystematic
public import Papers.arxiv_2609_37578.RegularOuter
public import Papers.arxiv_2609_37578.RegularChannel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strictly Regular Systematic Multipermutation Codes

Formalizes the threshold, outer capacity bounds, strictly $\lambda$-regular systematic SID and PID
encoders and decoders, Theorem `mp:thm:strict-regular`, the illustrative $t = 2$ redundancy
table, and concrete non-vacuity for Section 5.6
(`\subsection{Regular Profiles and the PID-to-SID Transition}`, ) of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- Threshold and outer capacity bounds: `strictRegSIDConst`, `strictRegPIDConst`,
  `strictRegThreshold`, `mpInnerSIDSpaceCard_le_regOuterCodeClass`,
  `mpInnerPIDDirectSpaceCard_le_regOuterCodeClass`.
- Strictly $\lambda$-regular SID encoder/decoder (`mp:eq:strict-regular-encoder`):
  `strictRegSIDOuterVec`, `strictRegSIDEnc`, `strictRegSIDCode`, `strictRegSIDDec`,
  `isStrictRegSystematic_strictRegSIDEnc`, `strictRegSIDDec_eq_some`,
  `strictRegSIDCode_isMPSIDCode`.
- Strictly $\lambda$-regular PID encoder/decoder (`mp:eq:strict-regular-encoder`):
  `strictRegPIDOuterVec`, `strictRegPIDEnc`, `strictRegPIDCode`, `strictRegPIDDec`,
  `isStrictRegSystematic_strictRegPIDEnc`, `strictRegPIDDec_eq_some`,
  `strictRegPIDCode_isMPPIDCode`.
- Main theorem, $t = 2$ table, and non-vacuity (`mp:thm:strict-regular`):
  `strict_regular_multiperm_codes`, `strictReg_redundancy_table_two`,
  `strict_regular_multiperm_nonvacuous`.

## Source correspondence

- `main_paper/multipermutation.tex` (`mp:subsec:regular`, `mp:eq:strict-regular-encoder`,
  `mp:thm:strict-regular`, `t = 2` redundancy table).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37578

/-! ### 1. Threshold and Regular Outer Capacity Bounds (§5.6) -/

/-- Constant factor $C_{\mathrm{SID}}(\lambda, t)$ ensuring regular outer SID capacity. -/
def strictRegSIDConst (lam t : ℕ) : ℕ :=
  let s := regSIDBlocks lam t
  64 * (t.factorial) ^ 2 * (lam.factorial) ^ s *
    outerColorCount (s * lam) t * outerMomentConst (s * lam) t

/-- Constant factor $C_{\mathrm{PID}}(\lambda, t)$ ensuring regular outer PID capacity. -/
def strictRegPIDConst (lam t : ℕ) : ℕ :=
  let s := regPIDBlocks lam t
  64 * ((t + 1) * t.factorial) ^ 2 * (lam.factorial) ^ s *
    outerColorCount (s * lam) t * outerMomentConst (s * lam) t

/-- Message-alphabet threshold $k_0(\lambda, t)$ depending only on $\lambda$ and $t$
(`mp:thm:strict-regular`). -/
def strictRegThreshold (lam t : ℕ) : ℕ :=
  max (max (systematicSIDThreshold t) (systematicPIDThreshold t))
    (max (t + 1) (max (strictRegSIDConst lam t) (strictRegPIDConst lam t)))

lemma strictRegThreshold_def (lam t : ℕ) :
    strictRegThreshold lam t =
      max (max (systematicSIDThreshold t) (systematicPIDThreshold t))
        (max (t + 1) (max (strictRegSIDConst lam t) (strictRegPIDConst lam t))) := by rfl

private lemma systematicSIDThreshold_le_of_strictReg {k lam t : ℕ}
    (hk : strictRegThreshold lam t ≤ k) : systematicSIDThreshold t ≤ k := by
  rw [strictRegThreshold_def] at hk
  exact (le_max_left _ _).trans ((le_max_left _ _).trans hk)

private lemma systematicPIDThreshold_le_of_strictReg {k lam t : ℕ}
    (hk : strictRegThreshold lam t ≤ k) : systematicPIDThreshold t ≤ k := by
  rw [strictRegThreshold_def] at hk
  exact (le_max_right _ _).trans ((le_max_left _ _).trans hk)

private lemma t_lt_of_strictRegThreshold {k lam t : ℕ} (hlam : 1 ≤ lam)
    (hk : strictRegThreshold lam t ≤ k) : t < k * lam := by
  rw [strictRegThreshold_def] at hk
  have ht1 : t + 1 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkle : k ≤ k * lam := Nat.le_mul_of_pos_right k hlam
  omega

private lemma strictRegSIDConst_le_of_strictReg {k lam t : ℕ}
    (hk : strictRegThreshold lam t ≤ k) : strictRegSIDConst lam t ≤ k := by
  rw [strictRegThreshold_def] at hk
  exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))

private lemma strictRegPIDConst_le_of_strictReg {k lam t : ℕ}
    (hk : strictRegThreshold lam t ≤ k) : strictRegPIDConst lam t ≤ k := by
  rw [strictRegThreshold_def] at hk
  exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))

/-- Outer SID capacity bound: for $\lambda \ge 2$, $t \ge 1$, and $k \ge k_0(\lambda, t)$,
$M_{\mathrm{SID}} \le |\mathcal{A}^{\mathrm{reg}}_{k\lambda, R_{\mathrm{SID}}, t, \lambda}|$. -/
theorem mpInnerSIDSpaceCard_le_regOuterCodeClass {k lam t : ℕ} (hlam : 2 ≤ lam) (ht : 1 ≤ t)
    (hk : strictRegThreshold lam t ≤ k) :
    mpInnerSIDSpaceCard (regProfile k lam) t ≤
      (regOuterCodeClass (k * lam) (regSIDBlocks lam t) lam t).card := by
  let s := regSIDBlocks lam t
  let n := k * lam
  let BQ := (lam.factorial) ^ s * outerColorCount (s * lam) t * outerMomentConst (s * lam) t
  have hBQ_pos : 0 < BQ :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.factorial_pos lam) s) (outerColorCount_pos _ _))
      (outerMomentConst_pos _ _)
  have htn : t < n := t_lt_of_strictRegThreshold (by omega) hk
  have hn_pos : 1 ≤ n := by omega
  have h5t : 5 * t ≤ s * lam := by
    have := five_mul_le_regSIDRedundancy hlam t
    rw [regSIDRedundancy_def, mul_comm lam s] at this
    exact this
  have hC : 64 * (t.factorial) ^ 2 * BQ ≤ n := by
    have h1 := (strictRegSIDConst_le_of_strictReg hk).trans
      (Nat.le_mul_of_pos_right k (by omega : 0 < lam))
    simpa [strictRegSIDConst, BQ, s, n, mul_assoc] using h1
  have hM :
      mpInnerSIDSpaceCard (regProfile k lam) t ≤ 64 * (t.factorial) ^ 2 * n ^ (4 * t - 1) := by
    have hlt := mpInnerSIDSpaceCard_lt (regProfile k lam) ht
      (by rw [profileLen_regProfile]; exact htn)
    simpa [profileLen_regProfile, n] using hlt.le
  have hA := regOuterCodeClass_card_mul_ge (n := n) (s := s) (lam := lam) (t := t) (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ hBQ_pos
  calc BQ * mpInnerSIDSpaceCard (regProfile k lam) t
      ≤ BQ * (64 * (t.factorial) ^ 2 * n ^ (4 * t - 1)) := Nat.mul_le_mul_left _ hM
    _ = (64 * (t.factorial) ^ 2 * BQ) * n ^ (4 * t - 1) := by ring
    _ ≤ n * n ^ (4 * t - 1) := Nat.mul_le_mul_right _ hC
    _ = n ^ ((4 * t - 1) + 1) := by rw [pow_succ']
    _ ≤ (n + 1) ^ ((4 * t - 1) + 1) := Nat.pow_le_pow_left (Nat.le_succ n) _
    _ ≤ (n + 1) ^ (s * lam - t) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ BQ * (regOuterCodeClass n s lam t).card := by simpa [BQ, mul_assoc] using hA

/-- Outer PID capacity bound: for $\lambda \ge 2$, $t \ge 1$, and $k \ge k_0(\lambda, t)$,
$M_{\mathrm{PID,dir}} \le |\mathcal{A}^{\mathrm{reg}}_{k\lambda, R_{\mathrm{PID}}, t, \lambda}|$. -/
theorem mpInnerPIDDirectSpaceCard_le_regOuterCodeClass {k lam t : ℕ} (hlam : 2 ≤ lam) (ht : 1 ≤ t)
    (hk : strictRegThreshold lam t ≤ k) :
    mpInnerPIDDirectSpaceCard (regProfile k lam) t ≤
      (regOuterCodeClass (k * lam) (regPIDBlocks lam t) lam t).card := by
  let s := regPIDBlocks lam t
  let n := k * lam
  let m := regProfile k lam
  let BQ := (lam.factorial) ^ s * outerColorCount (s * lam) t * outerMomentConst (s * lam) t
  have hBQ_pos : 0 < BQ :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.factorial_pos lam) s) (outerColorCount_pos _ _))
      (outerMomentConst_pos _ _)
  have hm : ∀ a : Fin k, 1 ≤ m a := fun a ↦ by
    dsimp only [m]; rw [regProfile_apply]; omega
  have htn : t < profileLen m := by
    rw [profileLen_regProfile]; exact t_lt_of_strictRegThreshold (by omega) hk
  have hn_pos : 1 ≤ n := by rw [profileLen_regProfile] at htn; omega
  have hsing : hasSingletonClass m = 0 := hasSingletonClass_regProfile_eq_zero hlam
  have heta : maxVanishCard m t ≤ regEta lam t := maxVanishCard_regProfile_le (by omega) t
  have h5t : 5 * t + 2 * regEta lam t ≤ s * lam := by
    have := five_mul_add_two_eta_le_regPIDRedundancy hlam t
    rw [regPIDRedundancy_def, mul_comm lam s] at this
    exact this
  have hC : 64 * ((t + 1) * t.factorial) ^ 2 * BQ ≤ n := by
    have h1 := (strictRegPIDConst_le_of_strictReg hk).trans
      (Nat.le_mul_of_pos_right k (by omega : 0 < lam))
    simpa [strictRegPIDConst, BQ, s, n, mul_assoc] using h1
  have hM : mpInnerPIDDirectSpaceCard m t ≤
      64 * ((t + 1) * t.factorial) ^ 2 * n ^ (4 * t - 1 + 2 * regEta lam t) := by
    have hlt := mpInnerPIDDirectSpaceCard_lt m hm ht htn
    have h1 := hlt.1.le.trans hlt.2
    rw [profileLen_regProfile, hsing, add_zero] at h1
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn_pos (by omega)))
  have hA := regOuterCodeClass_card_mul_ge (n := n) (s := s) (lam := lam) (t := t) (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ hBQ_pos
  calc BQ * mpInnerPIDDirectSpaceCard m t
      ≤ BQ * (64 * ((t + 1) * t.factorial) ^ 2 * n ^ (4 * t - 1 + 2 * regEta lam t)) :=
        Nat.mul_le_mul_left _ hM
    _ = (64 * ((t + 1) * t.factorial) ^ 2 * BQ) * n ^ (4 * t - 1 + 2 * regEta lam t) := by ring
    _ ≤ n * n ^ (4 * t - 1 + 2 * regEta lam t) := Nat.mul_le_mul_right _ hC
    _ = n ^ ((4 * t - 1 + 2 * regEta lam t) + 1) := by rw [pow_succ']
    _ ≤ (n + 1) ^ ((4 * t - 1 + 2 * regEta lam t) + 1) := Nat.pow_le_pow_left (Nat.le_succ n) _
    _ ≤ (n + 1) ^ (s * lam - t) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ BQ * (regOuterCodeClass n s lam t).card := by simpa [BQ, mul_assoc] using hA

/-! ### 2. Strictly Regular Systematic SID Encoder and Decoder (§5.6) -/

/-- Outer marker vector for the strictly $\lambda$-regular SID encoder ($\lambda \ge 2$). -/
noncomputable def strictRegSIDOuterVec (k lam t : ℕ) (x : RegMultiPerm k lam) :
    Fin (regSIDBlocks lam t * lam) → Fin (k * lam + 1) :=
  let s := regSIDBlocks lam t
  let A := regOuterCodeClass (k * lam) s lam t
  let j := mpSysSIDSyndromeIdx (regProfile k lam) t (mpInnerSIDSyndrome (regProfile k lam) t x)
  if hj : j < A.card then unrankOuterVec A j hj else fun _ ↦ 0

lemma strictRegSIDOuterVec_def (k lam t : ℕ) (x : RegMultiPerm k lam) :
    strictRegSIDOuterVec k lam t x =
      let s := regSIDBlocks lam t
      let A := regOuterCodeClass (k * lam) s lam t
      let j := mpSysSIDSyndromeIdx (regProfile k lam) t (mpInnerSIDSyndrome (regProfile k lam) t x)
      if hj : j < A.card then unrankOuterVec A j hj else fun _ ↦ 0 := by rfl

/-- Strictly $\lambda$-regular systematic $t$-SID encoder
$\mathrm{Enc}^{\mathrm{SID},\mathrm{reg}}_{k,\lambda,t}$ (`mp:eq:strict-regular-encoder`). -/
noncomputable def strictRegSIDEnc (k lam t : ℕ) (x : RegMultiPerm k lam) :
    RegMultiPerm (k + regSIDBlocks lam t) lam :=
  if h1 : lam = 1 then
    regCast (by rw [h1, regSIDBlocks_one]) h1.symm
      ((regOnePermEquiv (k + 4 * t)).symm
        (systematicSIDEnc k t (regOnePermEquiv k (regCast rfl h1 x))))
  else
    interleaveReg (strictRegSIDOuterVec k lam t x) x

lemma strictRegSIDEnc_def (k lam t : ℕ) (x : RegMultiPerm k lam) :
    strictRegSIDEnc k lam t x =
      if h1 : lam = 1 then
        regCast (by rw [h1, regSIDBlocks_one]) h1.symm
          ((regOnePermEquiv (k + 4 * t)).symm
            (systematicSIDEnc k t (regOnePermEquiv k (regCast rfl h1 x))))
      else
        interleaveReg (strictRegSIDOuterVec k lam t x) x := by rfl

/-- Strictly $\lambda$-regular systematic $t$-SID codebook. -/
noncomputable def strictRegSIDCode (k lam t : ℕ) :
    Finset (RegMultiPerm (k + regSIDBlocks lam t) lam) :=
  Finset.univ.image (strictRegSIDEnc k lam t)

lemma strictRegSIDCode_def (k lam t : ℕ) :
    strictRegSIDCode k lam t = Finset.univ.image (strictRegSIDEnc k lam t) := by rfl

/-- Explicit decoder for `strictRegSIDEnc` (`mp:thm:strict-regular`). -/
noncomputable def strictRegSIDDec (k lam t : ℕ) (y : List (Fin (k + regSIDBlocks lam t))) :
    Option (RegMultiPerm k lam) :=
  if h1 : lam = 1 then
    (systematicSIDDec k t (y.map (finCongr (by rw [h1, regSIDBlocks_one])))).map
      (fun μ ↦ regCast rfl h1.symm ((regOnePermEquiv k).symm μ))
  else
    let s := regSIDBlocks lam t
    let A := regOuterCodeClass (k * lam) s lam t
    match outerDictLookup t A (thetaProj (k * lam) y.stdPerm) with
    | none => none
    | some z =>
      let j := rankOuterVec A z
      if j < mpInnerSIDSpaceCard (regProfile k lam) t then
        let γ := mpSysSIDSyndromeOfIdx (regProfile k lam) t j
        let yd := mpExtractDataSID k s y
        residualAmpDecode .sid (regProfile k lam) t
          (mpInnerSIDL (profileLen (regProfile k lam)) t)
          (profileLen (regProfile k lam) - yd.length) (fun u ↦ mpVTSyndrome u.1) yd γ
      else none

lemma strictRegSIDDec_def (k lam t : ℕ) (y : List (Fin (k + regSIDBlocks lam t))) :
    strictRegSIDDec k lam t y =
      if h1 : lam = 1 then
        (systematicSIDDec k t (y.map (finCongr (by rw [h1, regSIDBlocks_one])))).map
          (fun μ ↦ regCast rfl h1.symm ((regOnePermEquiv k).symm μ))
      else
        let s := regSIDBlocks lam t
        let A := regOuterCodeClass (k * lam) s lam t
        match outerDictLookup t A (thetaProj (k * lam) y.stdPerm) with
        | none => none
        | some z =>
          let j := rankOuterVec A z
          if j < mpInnerSIDSpaceCard (regProfile k lam) t then
            let γ := mpSysSIDSyndromeOfIdx (regProfile k lam) t j
            let yd := mpExtractDataSID k s y
            residualAmpDecode .sid (regProfile k lam) t
              (mpInnerSIDL (profileLen (regProfile k lam)) t)
              (profileLen (regProfile k lam) - yd.length) (fun u ↦ mpVTSyndrome u.1) yd γ
          else none := by rfl

theorem isStrictRegSystematic_strictRegSIDEnc (k lam t : ℕ) :
    IsStrictRegSystematic (strictRegSIDEnc k lam t) := by
  refine isStrictRegSystematic_of_filterSeq fun x ↦ ?_
  rw [strictRegSIDEnc_def]
  split_ifs with h1
  · exact filterSeq_regOnePermEquiv_cast (by rw [h1, regSIDBlocks_one]) h1
      (isFullSystematic_systematicSIDEnc k t) x
  · exact interleaveReg_filterSeq (strictRegSIDOuterVec k lam t x) x

private lemma strictRegSIDOuterVec_mem_and_rank {k lam t : ℕ} (hlam : 2 ≤ lam) (ht : 1 ≤ t)
    (hk : strictRegThreshold lam t ≤ k) (x : RegMultiPerm k lam) :
    strictRegSIDOuterVec k lam t x ∈ regOuterCodeClass (k * lam) (regSIDBlocks lam t) lam t ∧
      rankOuterVec (regOuterCodeClass (k * lam) (regSIDBlocks lam t) lam t)
          (strictRegSIDOuterVec k lam t x) =
        mpSysSIDSyndromeIdx (regProfile k lam) t (mpInnerSIDSyndrome (regProfile k lam) t x) := by
  have htn : t < k * lam := t_lt_of_strictRegThreshold (by omega) hk
  have hn_pos : 1 ≤ profileLen (regProfile k lam) := by rw [profileLen_regProfile]; omega
  have hj : mpSysSIDSyndromeIdx (regProfile k lam) t (mpInnerSIDSyndrome (regProfile k lam) t x) <
      (regOuterCodeClass (k * lam) (regSIDBlocks lam t) lam t).card :=
    (mpSysSIDSyndromeIdx_lt hn_pos t _).trans_le
      (mpInnerSIDSpaceCard_le_regOuterCodeClass hlam ht hk)
  rw [strictRegSIDOuterVec_def]
  dsimp only
  simp only [hj, ↓reduceDIte]
  exact ⟨unrankOuterVec_mem _ _ _, rankOuterVec_unrankOuterVec _ _ _⟩

private lemma mpExtractDataSID_filter {k s : ℕ} (l : List (Fin (k + s))) :
    mpExtractDataSID k s (l.filter fun a : Fin (k + s) ↦ decide (a.val < k)) =
      mpExtractDataSID k s l := by
  rw [mpExtractDataSID_def, mpExtractDataSID_def]
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a.val < k <;> simp [h, ih]

private lemma length_mpExtractDataSID' {k s : ℕ} (l : List (Fin (k + s))) :
    (mpExtractDataSID k s l).length =
      (l.filter fun a : Fin (k + s) ↦ decide (a.val < k)).length := by
  rw [mpExtractDataSID_def]
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a.val < k <;> simp [h, ih]

private lemma length_filter_add_not {α : Type*} (l : List α) (P : α → Bool) :
    (l.filter P).length + (l.filter fun a ↦ !P a).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a <;> simp [h] <;> omega

private lemma mpExtractDataSID_interleaveReg_mem_mpSIDDescendantsLe {k s lam t : ℕ}
    (z : Fin (s * lam) → Fin (k * lam + 1)) (x : RegMultiPerm k lam)
    {y : List (Fin (k + s))} (hy : y ∈ mpSIDDescendantsLe t (interleaveReg z x).1) :
    mpExtractDataSID k s y ∈ mpSIDDescendantsLe t x.1 := by
  obtain ⟨d, hd, hyd⟩ := mem_mpSIDDescendantsLe_iff.mp hy
  obtain ⟨I, hI, rfl⟩ := mem_mpSIDDescendantsExact_iff.mp hyd
  let c := interleaveReg z x
  let P : Fin (k + s) → Bool := fun a ↦ decide (a.val < k)
  have hof : mpExtractDataSID k s (List.ofFn c.1) = List.ofFn x.1 := by
    rw [← mpExtractDataSID_filter, ← filterSeq_def, interleaveReg_filterSeq z x,
      mpExtractDataSID_def, List.filterMap_map]
    have hcomp : ((fun a : Fin (k + s) ↦ if h : a.val < k then some ⟨a.val, h⟩ else none) ∘
        Fin.castAdd s) = some := by funext a; simp
    rw [hcomp, List.filterMap_some]
  have hsub : List.Sublist (mpExtractDataSID k s (mpDelSID I c.1)) (List.ofFn x.1) := by
    rw [← hof, mpExtractDataSID_def, mpExtractDataSID_def, mpDelSID_def]
    exact (delSIDList_sublist I c.1).filterMap _
  have hc_filterP : ((List.ofFn c.1).filter P).length = k * lam := by
    rw [← filterSeq_def, interleaveReg_filterSeq z x, List.length_map, List.length_ofFn,
      profileLen_regProfile]
  have hc_len : (List.ofFn c.1).length = k * lam + s * lam := by
    rw [List.length_ofFn, profileLen_regProfile, Nat.add_mul]
  have hc_notP : ((List.ofFn c.1).filter fun a ↦ !P a).length = s * lam := by
    have := length_filter_add_not (List.ofFn c.1) P
    omega
  have hy_notP : ((mpDelSID I c.1).filter fun a ↦ !P a).length ≤ s * lam := by
    rw [← hc_notP, mpDelSID_def]
    exact ((delSIDList_sublist I c.1).filter _).length_le
  have hy_len : (mpDelSID I c.1).length = k * lam + s * lam - I.card := by
    have h1 := length_mpDelSID I c.1
    have h2 := profileLen_regProfile (k + s) lam
    rw [Nat.add_mul] at h2
    omega
  have hy_P_ge : k * lam - I.card ≤ (mpExtractDataSID k s (mpDelSID I c.1)).length := by
    have := length_filter_add_not (mpDelSID I c.1) P
    rw [length_mpExtractDataSID']
    dsimp only [P] at hy_notP this
    omega
  obtain ⟨J, hJ⟩ := exists_finset_ofFn_subseq_eq_of_sublist x.1 hsub
  have hJc : J.card = (mpExtractDataSID k s (mpDelSID I c.1)).length := by
    have := congrArg List.length hJ
    simpa using this
  have hcompl_card : Jᶜ.card ≤ t := by
    have h1 : Jᶜ.card = profileLen (regProfile k lam) - J.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have h2 := profileLen_regProfile k lam
    omega
  refine mem_mpSIDDescendantsLe_iff.mpr ⟨Jᶜ.card, hcompl_card,
    mem_mpSIDDescendantsExact_iff.mpr ⟨Jᶜ, rfl, ?_⟩⟩
  rw [mpDelSID_def, delSIDList_eq_ofFn_subseq, compl_compl, hJ]

/-- Exact recovery of `strictRegSIDDec` on any up-to-$t$ SID descendant
(`mp:thm:strict-regular`). -/
theorem strictRegSIDDec_eq_some {k lam t : ℕ} (hlam : 1 ≤ lam) (ht : 1 ≤ t)
    (hk : strictRegThreshold lam t ≤ k) (x : RegMultiPerm k lam)
    {y : List (Fin (k + regSIDBlocks lam t))}
    (hy : y ∈ mpSIDDescendantsLe t (strictRegSIDEnc k lam t x).1) :
    strictRegSIDDec k lam t y = some x := by
  by_cases h1 : lam = 1
  · subst h1
    have hk_sid : systematicSIDThreshold t ≤ k := systematicSIDThreshold_le_of_strictReg hk
    have hy' : y ∈ mpSIDDescendantsLe t
        (regCast (by rw [regSIDBlocks_one]) rfl
          ((regOnePermEquiv (k + 4 * t)).symm
            (systematicSIDEnc k t (regOnePermEquiv k x)))).1 := by
      have hy0 := hy
      rw [strictRegSIDEnc_def] at hy0
      simp only [↓reduceDIte, regCast_rfl] at hy0
      exact hy0
    have hy'' := (mpSIDDescendantsLe_regCast_iff _ _ _ _).mp hy'
    have hy_perm := (mpSIDDescendantsLe_regOnePermEquiv_symm_iff
      (systematicSIDEnc k t (regOnePermEquiv k x)) _).mp hy''
    have hdec := systematicSIDDec_eq_some ht hk_sid (regOnePermEquiv k x) hy_perm
    rw [strictRegSIDDec_def]
    simp only [↓reduceDIte]
    have hmap :
        y.map (finCongr (by rw [regSIDBlocks_one] : k + regSIDBlocks 1 t = k + 4 * t)) =
          y.map (finCongr (by rw [regSIDBlocks_one] : k + 4 * t = k + regSIDBlocks 1 t).symm) :=
      rfl
    rw [hmap, hdec]
    simp only [Option.map_some, regCast_rfl]
    exact congrArg some ((regOnePermEquiv k).symm_apply_apply x)
  · have hlam2 : 2 ≤ lam := by omega
    have htn : t < profileLen (regProfile k lam) := by
      rw [profileLen_regProfile]; exact t_lt_of_strictRegThreshold hlam hk
    have hn1 : 1 ≤ profileLen (regProfile k lam) := by omega
    have hr2 : 2 * t ≤ regSIDBlocks lam t * lam := by
      have := five_mul_le_regSIDRedundancy hlam2 t
      rw [regSIDRedundancy_def, mul_comm lam (regSIDBlocks lam t)] at this
      omega
    obtain ⟨hz, hrank⟩ := strictRegSIDOuterVec_mem_and_rank hlam2 ht hk x
    have hy' : y ∈ mpSIDDescendantsLe t (interleaveReg (strictRegSIDOuterVec k lam t x) x).1 := by
      simpa [strictRegSIDEnc_def, h1] using hy
    have hlook := outerDictLookup_regSID_eq_some hr2 hz x hy'
    have hj_lt : rankOuterVec (regOuterCodeClass (k * lam) (regSIDBlocks lam t) lam t)
        (strictRegSIDOuterVec k lam t x) < mpInnerSIDSpaceCard (regProfile k lam) t :=
      hrank ▸ mpSysSIDSyndromeIdx_lt hn1 t _
    have hγ : mpSysSIDSyndromeOfIdx (regProfile k lam) t
        (rankOuterVec (regOuterCodeClass (k * lam) (regSIDBlocks lam t) lam t)
          (strictRegSIDOuterVec k lam t x)) =
        mpInnerSIDSyndrome (regProfile k lam) t x :=
      hrank ▸ mpSysSIDSyndromeOfIdx_idx hn1 t _
    obtain ⟨δ, hδ, hyd⟩ := mem_mpSIDDescendantsLe_iff.mp
      (mpExtractDataSID_interleaveReg_mem_mpSIDDescendantsLe _ x hy')
    have hlen : profileLen (regProfile k lam) -
        (mpExtractDataSID k (regSIDBlocks lam t) y).length = δ := by
      have hl := length_mem_mpSIDDescendantsExact hyd; omega
    rw [strictRegSIDDec_def]
    simp only [h1, ↓reduceDIte]
    rw [hlook]
    simp only [hj_lt, ↓reduceIte, hγ, hlen]
    exact residualAmpDecode_eq_some .sid (regProfile k lam) hn1 (le_of_lt htn) hδ
      (fun u ↦ mpVTSyndrome u.1)
      (fun a w ↦ card_mpSID_residual_parents_le (regProfile k lam) ht (le_of_lt htn) w a) x hyd

/-- Error-correction property `IsMPSIDCode` for `strictRegSIDCode` (`mp:thm:strict-regular`). -/
theorem strictRegSIDCode_isMPSIDCode {k lam t : ℕ} (hlam : 1 ≤ lam) (ht : 1 ≤ t)
    (hk : strictRegThreshold lam t ≤ k) :
    IsMPSIDCode (regProfile (k + regSIDBlocks lam t) lam) t (strictRegSIDCode k lam t) := by
  intro c₁ hc₁ c₂ hc₂ hne
  rw [strictRegSIDCode_def] at hc₁ hc₂
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hc₁
  obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hc₂
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  have heq := Option.some.inj
    ((strictRegSIDDec_eq_some hlam ht hk x₁ hy₁).symm.trans
      (strictRegSIDDec_eq_some hlam ht hk x₂ hy₂))
  exact hne (congrArg (strictRegSIDEnc k lam t) heq)

/-! ### 3. Strictly Regular Systematic PID Encoder, Decoder, and Main Theorem (§5.6) -/

/-- Outer marker vector for the strictly $\lambda$-regular PID encoder
($2 \le \lambda \le t$). -/
noncomputable def strictRegPIDOuterVec (k lam t : ℕ) (x : RegMultiPerm k lam) :
    Fin (regPIDBlocks lam t * lam) → Fin (k * lam + 1) :=
  let s := regPIDBlocks lam t
  let A := regOuterCodeClass (k * lam) s lam t
  let j := mpSysPIDDirectSyndromeIdx (regProfile k lam) t
    (mpInnerPIDDirectSyndrome (regProfile k lam) t x)
  if hj : j < A.card then unrankOuterVec A j hj else fun _ ↦ 0

lemma strictRegPIDOuterVec_def (k lam t : ℕ) (x : RegMultiPerm k lam) :
    strictRegPIDOuterVec k lam t x =
      let s := regPIDBlocks lam t
      let A := regOuterCodeClass (k * lam) s lam t
      let j := mpSysPIDDirectSyndromeIdx (regProfile k lam) t
        (mpInnerPIDDirectSyndrome (regProfile k lam) t x)
      if hj : j < A.card then unrankOuterVec A j hj else fun _ ↦ 0 := by rfl

/-- Strictly $\lambda$-regular systematic $t$-PID encoder
$\mathrm{Enc}^{\mathrm{PID},\mathrm{reg}}_{k,\lambda,t}$ (`mp:eq:strict-regular-encoder`),
delegating identically to `strictRegSIDEnc` whenever $\lambda > t$. -/
noncomputable def strictRegPIDEnc (k lam t : ℕ) (x : RegMultiPerm k lam) :
    RegMultiPerm (k + regPIDBlocks lam t) lam :=
  if h1 : lam = 1 then
    regCast (by rw [h1, regPIDBlocks_one]) h1.symm
      ((regOnePermEquiv (k + (7 * t - 1))).symm
        (systematicPIDEnc k t (regOnePermEquiv k (regCast rfl h1 x))))
  else if htl : t < lam then
    strictRegCast (congrArg (k + ·) (regPIDBlocks_of_lt h1 htl).symm)
      (strictRegSIDEnc k lam t x)
  else
    interleaveReg (strictRegPIDOuterVec k lam t x) x

lemma strictRegPIDEnc_def (k lam t : ℕ) (x : RegMultiPerm k lam) :
    strictRegPIDEnc k lam t x =
      if h1 : lam = 1 then
        regCast (by rw [h1, regPIDBlocks_one]) h1.symm
          ((regOnePermEquiv (k + (7 * t - 1))).symm
            (systematicPIDEnc k t (regOnePermEquiv k (regCast rfl h1 x))))
      else if htl : t < lam then
        strictRegCast (congrArg (k + ·) (regPIDBlocks_of_lt h1 htl).symm)
          (strictRegSIDEnc k lam t x)
      else
        interleaveReg (strictRegPIDOuterVec k lam t x) x := by rfl

/-- Strictly $\lambda$-regular systematic $t$-PID codebook. -/
noncomputable def strictRegPIDCode (k lam t : ℕ) :
    Finset (RegMultiPerm (k + regPIDBlocks lam t) lam) :=
  Finset.univ.image (strictRegPIDEnc k lam t)

lemma strictRegPIDCode_def (k lam t : ℕ) :
    strictRegPIDCode k lam t = Finset.univ.image (strictRegPIDEnc k lam t) := by rfl

/-- Explicit decoder for `strictRegPIDEnc` (`mp:thm:strict-regular`). -/
noncomputable def strictRegPIDDec (k lam t : ℕ) (y : List ℕ) :
    Option (RegMultiPerm k lam) :=
  if h1 : lam = 1 then
    if hy : y.length ≤ k + (7 * t - 1) then
      let d := k + (7 * t - 1) - y.length
      have hdy : y.length = k + (7 * t - 1) - d := by omega
      (systematicPIDDec k t d ((finCongr hdy).permCongr y.stdPerm)).map
        (fun μ ↦ regCast rfl h1.symm ((regOnePermEquiv k).symm μ))
    else none
  else if t < lam then
    if hy : ∀ a ∈ y, a < k + regSIDBlocks lam t then
      strictRegSIDDec k lam t (y.attach.map fun ⟨a, ha⟩ ↦ ⟨a, hy a ha⟩)
    else none
  else
    let s := regPIDBlocks lam t
    let A := regOuterCodeClass (k * lam) s lam t
    match outerDictLookup t A (thetaProj (k * lam) y.stdPerm) with
    | none => none
    | some z =>
      let j := rankOuterVec A z
      if j < mpInnerPIDDirectSpaceCard (regProfile k lam) t then
        let γ := mpSysPIDDirectSyndromeOfIdx (regProfile k lam) t j
        ((List.finRange (Fintype.card (RegMultiPerm k lam))).map
          (multiPermLexRankEquiv (regProfile k lam)).symm).find? fun x' ↦
          decide (y ∈ mpPIDDescendantsLe t (interleaveReg z x').1 ∧
            mpInnerPIDDirectSyndrome (regProfile k lam) t x' = γ)
      else none

lemma strictRegPIDDec_def (k lam t : ℕ) (y : List ℕ) :
    strictRegPIDDec k lam t y =
      if h1 : lam = 1 then
        if hy : y.length ≤ k + (7 * t - 1) then
          let d := k + (7 * t - 1) - y.length
          have hdy : y.length = k + (7 * t - 1) - d := by omega
          (systematicPIDDec k t d ((finCongr hdy).permCongr y.stdPerm)).map
            (fun μ ↦ regCast rfl h1.symm ((regOnePermEquiv k).symm μ))
        else none
      else if t < lam then
        if hy : ∀ a ∈ y, a < k + regSIDBlocks lam t then
          strictRegSIDDec k lam t (y.attach.map fun ⟨a, ha⟩ ↦ ⟨a, hy a ha⟩)
        else none
      else
        let s := regPIDBlocks lam t
        let A := regOuterCodeClass (k * lam) s lam t
        match outerDictLookup t A (thetaProj (k * lam) y.stdPerm) with
        | none => none
        | some z =>
          let j := rankOuterVec A z
          if j < mpInnerPIDDirectSpaceCard (regProfile k lam) t then
            let γ := mpSysPIDDirectSyndromeOfIdx (regProfile k lam) t j
            ((List.finRange (Fintype.card (RegMultiPerm k lam))).map
              (multiPermLexRankEquiv (regProfile k lam)).symm).find? fun x' ↦
              decide (y ∈ mpPIDDescendantsLe t (interleaveReg z x').1 ∧
                mpInnerPIDDirectSyndrome (regProfile k lam) t x' = γ)
          else none := by rfl

private lemma filterSeq_strictRegCast' {k s₁ s₂ lam : ℕ} (hs : s₁ = s₂)
    (c : RegMultiPerm (k + s₁) lam) :
    filterSeq (strictRegCast (congrArg (k + ·) hs) c).1 (fun a : Fin (k + s₂) ↦ a.val < k) =
      (filterSeq c.1 (fun a : Fin (k + s₁) ↦ a.val < k)).map
        (finCongr (congrArg (k + ·) hs)) := by
  subst hs
  simp

theorem isStrictRegSystematic_strictRegPIDEnc (k lam t : ℕ) :
    IsStrictRegSystematic (strictRegPIDEnc k lam t) := by
  refine isStrictRegSystematic_of_filterSeq fun x ↦ ?_
  rw [strictRegPIDEnc_def]
  split_ifs with h1 htl
  · exact filterSeq_regOnePermEquiv_cast (by rw [h1, regPIDBlocks_one]) h1
      (isFullSystematic_systematicPIDEnc k t) x
  · rw [filterSeq_strictRegCast' (regPIDBlocks_of_lt h1 htl).symm (strictRegSIDEnc k lam t x),
      (isStrictRegSystematic_iff.mp (isStrictRegSystematic_strictRegSIDEnc k lam t)).2 x,
      List.map_map]
    refine List.map_congr_left fun a _ ↦ ?_
    ext; simp
  · exact interleaveReg_filterSeq (strictRegPIDOuterVec k lam t x) x

private lemma mpPIDDescendantsLe_strictRegCast_iff {k₁ k₂ lam t : ℕ} (h : k₁ = k₂)
    (c : RegMultiPerm k₁ lam) (y : List ℕ) :
    y ∈ mpPIDDescendantsLe t (strictRegCast h c).1 ↔ y ∈ mpPIDDescendantsLe t c.1 := by
  subst h
  simp

private lemma strictRegPIDOuterVec_mem_and_rank {k lam t : ℕ} (hlam : 2 ≤ lam) (ht : 1 ≤ t)
    (hk : strictRegThreshold lam t ≤ k) (x : RegMultiPerm k lam) :
    strictRegPIDOuterVec k lam t x ∈ regOuterCodeClass (k * lam) (regPIDBlocks lam t) lam t ∧
      rankOuterVec (regOuterCodeClass (k * lam) (regPIDBlocks lam t) lam t)
          (strictRegPIDOuterVec k lam t x) =
        mpSysPIDDirectSyndromeIdx (regProfile k lam) t
          (mpInnerPIDDirectSyndrome (regProfile k lam) t x) := by
  have htn : t < k * lam := t_lt_of_strictRegThreshold (by omega) hk
  have hn_pos : 1 ≤ profileLen (regProfile k lam) := by rw [profileLen_regProfile]; omega
  have hj : mpSysPIDDirectSyndromeIdx (regProfile k lam) t
        (mpInnerPIDDirectSyndrome (regProfile k lam) t x) <
      (regOuterCodeClass (k * lam) (regPIDBlocks lam t) lam t).card :=
    (mpSysPIDDirectSyndromeIdx_lt hn_pos t _).trans_le
      (mpInnerPIDDirectSpaceCard_le_regOuterCodeClass hlam ht hk)
  rw [strictRegPIDOuterVec_def]
  dsimp only
  simp only [hj, ↓reduceDIte]
  exact ⟨unrankOuterVec_mem _ _ _, rankOuterVec_unrankOuterVec _ _ _⟩

/-- Exact recovery of `strictRegPIDDec` on any up-to-$t$ PID descendant
(`mp:thm:strict-regular`). -/
theorem strictRegPIDDec_eq_some {k lam t : ℕ} (hlam : 1 ≤ lam) (ht : 1 ≤ t)
    (hk : strictRegThreshold lam t ≤ k) (x : RegMultiPerm k lam) {y : List ℕ}
    (hy : y ∈ mpPIDDescendantsLe t (strictRegPIDEnc k lam t x).1) :
    strictRegPIDDec k lam t y = some x := by
  by_cases h1 : lam = 1
  · subst h1
    have hk_pid : systematicPIDThreshold t ≤ k := systematicPIDThreshold_le_of_strictReg hk
    have hy' : y ∈ mpPIDDescendantsLe t
        ((regOnePermEquiv (k + (7 * t - 1))).symm
          (systematicPIDEnc k t (regOnePermEquiv k x))).1 := by
      have hy0 := hy
      rw [strictRegPIDEnc_def] at hy0
      simp only [↓reduceDIte, regCast_rfl] at hy0
      exact (mpPIDDescendantsLe_regCast_iff _ _ _ _).mp hy0
    obtain ⟨hlen, hdy, hd_le, hperm⟩ :=
      mpPIDDescendantsLe_regOnePermEquiv_symm_to_perm
        (systematicPIDEnc k t (regOnePermEquiv k x)) hy'
    have hdec := systematicPIDDec_eq_some ht hk_pid hd_le (regOnePermEquiv k x) hperm
    rw [strictRegPIDDec_def]
    simp only [↓reduceDIte, hlen, hdec, Option.map_some, regCast_rfl]
    exact congrArg some ((regOnePermEquiv k).symm_apply_apply x)
  · by_cases htl : t < lam
    · have hy_sid : y ∈ mpPIDDescendantsLe t (strictRegSIDEnc k lam t x).1 := by
        have hy' := hy
        rw [strictRegPIDEnc_def] at hy'
        simp only [h1, ↓reduceDIte, htl] at hy'
        rwa [mpPIDDescendantsLe_strictRegCast_iff] at hy'
      rw [strictRegChannel_pidDescendantsLe_eq_image htl] at hy_sid
      obtain ⟨ys, hys_mem, hys_map⟩ := Finset.mem_image.mp hy_sid
      have hy_lt : ∀ a ∈ y, a < k + regSIDBlocks lam t := fun a ha ↦ by
        rw [← hys_map, List.mem_map] at ha
        rcases ha with ⟨b, _, rfl⟩
        exact b.isLt
      have hys_eq :
          (y.attach.map fun ⟨a, ha⟩ ↦ (⟨a, hy_lt a ha⟩ : Fin (k + regSIDBlocks lam t))) = ys := by
        refine List.map_injective_iff.mpr Fin.val_injective ?_
        rw [List.map_map]
        simpa [Function.comp_def] using hys_map.symm
      rw [strictRegPIDDec_def]
      simp only [h1, ↓reduceDIte, htl, ↓reduceIte]
      split_ifs
      rw [hys_eq]
      exact strictRegSIDDec_eq_some hlam ht hk x hys_mem
    · have hlam2 : 2 ≤ lam := by omega
      have hm : ∀ a : Fin k, 1 ≤ regProfile k lam a := fun a ↦ by rw [regProfile_apply]; omega
      have htn : t < profileLen (regProfile k lam) := by
        rw [profileLen_regProfile]; exact t_lt_of_strictRegThreshold hlam hk
      have hn1 : 1 ≤ profileLen (regProfile k lam) := by omega
      have hr2 : 2 * t ≤ regPIDBlocks lam t * lam := by
        have := five_mul_add_two_eta_le_regPIDRedundancy hlam2 t
        rw [regPIDRedundancy_def, mul_comm lam (regPIDBlocks lam t)] at this
        omega
      obtain ⟨hz, hrank⟩ := strictRegPIDOuterVec_mem_and_rank hlam2 ht hk x
      have hy' : y ∈ mpPIDDescendantsLe t (interleaveReg (strictRegPIDOuterVec k lam t x) x).1 := by
        simpa [strictRegPIDEnc_def, h1, htl] using hy
      set z := strictRegPIDOuterVec k lam t x
      have hlook := outerDictLookup_regPID_eq_some hr2 hz x hy'
      have hj_lt : rankOuterVec (regOuterCodeClass (k * lam) (regPIDBlocks lam t) lam t) z <
          mpInnerPIDDirectSpaceCard (regProfile k lam) t :=
        hrank ▸ mpSysPIDDirectSyndromeIdx_lt hn1 t _
      have hγ : mpSysPIDDirectSyndromeOfIdx (regProfile k lam) t
          (rankOuterVec (regOuterCodeClass (k * lam) (regPIDBlocks lam t) lam t) z) =
          mpInnerPIDDirectSyndrome (regProfile k lam) t x :=
        hrank ▸ mpSysPIDDirectSyndromeOfIdx_idx hn1 t _
      let Lx := (List.finRange (Fintype.card (RegMultiPerm k lam))).map
        (multiPermLexRankEquiv (regProfile k lam)).symm
      let P : RegMultiPerm k lam → Bool := fun x' ↦
        decide (y ∈ mpPIDDescendantsLe t (interleaveReg z x').1 ∧
          mpInnerPIDDirectSyndrome (regProfile k lam) t x' =
            mpInnerPIDDirectSyndrome (regProfile k lam) t x)
      have hx_mem : x ∈ Lx := List.mem_map.mpr
        ⟨multiPermLexRankEquiv (regProfile k lam) x, List.mem_finRange _,
          (multiPermLexRankEquiv (regProfile k lam)).symm_apply_apply x⟩
      have hxP : P x = true := by simp [P, hy']
      obtain ⟨x', hx'find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨x, hx_mem, hxP⟩)
      have hx'P : P x' = true := List.find?_some hx'find
      dsimp only [P] at hx'P
      have hx'prop := decide_eq_true_eq.mp hx'P
      have hx'_eq : x' = x := by
        by_contra hne
        obtain ⟨v, hvx', hvx⟩ := regular_common_data_pid_le hx'prop.1 hy'
        exact Finset.disjoint_left.mp
          (mpInnerPIDDirectSyndrome_fiber_corrects (regProfile k lam) hm ht htn
            (mpInnerPIDDirectSyndrome (regProfile k lam) t x)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'prop.2⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hne) hvx' hvx
      rw [strictRegPIDDec_def]
      simp only [h1, ↓reduceDIte, htl, ↓reduceIte]
      rw [hlook]
      simp only [hj_lt, ↓reduceIte, hγ]
      exact hx'find.trans (congrArg some hx'_eq)

/-- Error-correction property `IsMPPIDCode` for `strictRegPIDCode` (`mp:thm:strict-regular`). -/
theorem strictRegPIDCode_isMPPIDCode {k lam t : ℕ} (hlam : 1 ≤ lam) (ht : 1 ≤ t)
    (hk : strictRegThreshold lam t ≤ k) :
    IsMPPIDCode (regProfile (k + regPIDBlocks lam t) lam) t (strictRegPIDCode k lam t) := by
  intro c₁ hc₁ c₂ hc₂ hne
  rw [strictRegPIDCode_def] at hc₁ hc₂
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hc₁
  obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hc₂
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  have heq := Option.some.inj
    ((strictRegPIDDec_eq_some hlam ht hk x₁ hy₁).symm.trans
      (strictRegPIDDec_eq_some hlam ht hk x₂ hy₂))
  exact hne (congrArg (strictRegPIDEnc k lam t) heq)

private lemma regCodeRedundancyConst_mono {s₁ s₂ lam : ℕ} (hs : s₁ ≤ s₂) :
    regCodeRedundancyConst s₁ lam ≤ regCodeRedundancyConst s₂ lam := by
  rw [regCodeRedundancyConst_def, regCodeRedundancyConst_def]
  have h1 : ∑ j ∈ Finset.range (s₁ * lam), Real.logb 2 ((j + 2 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range (s₂ * lam), Real.logb 2 ((j + 2 : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.mul_le_mul_right lam hs))
      fun j _ _ ↦ Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ j + 2))
  have h2 : (s₁ : ℝ) * Real.logb 2 (lam.factorial : ℝ) ≤
      (s₂ : ℝ) * Real.logb 2 (lam.factorial : ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
      (Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.factorial_pos lam))
  linarith

/-- **Strictly Regular Systematic Multipermutation Codes** (`mp:thm:strict-regular`):
fix integers $t, \lambda \ge 1$. For all sufficiently large message alphabet sizes $k$:
(i) `strictRegSIDEnc` is strictly $\lambda$-regular systematic, `strictRegSIDCode` corrects up to
$t$ SIDs with exact decoder `strictRegSIDDec`, and $|\mathrm{red} - R_{\mathrm{SID}}^{\mathrm{reg}}
\log_2(k\lambda)| \le C(\lambda, t)$;
(ii) `strictRegPIDEnc` is strictly $\lambda$-regular systematic, `strictRegPIDCode` corrects up to
$t$ PIDs with exact decoder `strictRegPIDDec`, and $|\mathrm{red} - R_{\mathrm{PID}}^{\mathrm{reg}}
\log_2(k\lambda)| \le C(\lambda, t)$;
(iii) if $\lambda > t$, the PID and SID error balls coincide on every codeword, `strictRegPIDEnc`
coincides with `strictRegSIDEnc` (up to cast `regPIDBlocks lam t = regSIDBlocks lam t`),
`strictRegSIDCode` itself corrects $t$ PIDs, and
$R_{\mathrm{PID}}^{\mathrm{reg}}(\lambda, t) = R_{\mathrm{SID}}^{\mathrm{reg}}(\lambda, t) =
\lambda \lceil 5t/\lambda \rceil$. -/
theorem strict_regular_multiperm_codes {t lam : ℕ} (ht : 1 ≤ t) (hlam : 1 ≤ lam) :
    ∃ (K₀ : ℕ) (C : ℝ),
      ∀ k : ℕ, K₀ ≤ k →
        (IsStrictRegSystematic (strictRegSIDEnc k lam t) ∧
          IsMPSIDCode (regProfile (k + regSIDBlocks lam t) lam) t (strictRegSIDCode k lam t) ∧
          (∀ (x : RegMultiPerm k lam) (y : List (Fin (k + regSIDBlocks lam t))),
            y ∈ mpSIDDescendantsLe t (strictRegSIDEnc k lam t x).1 →
              strictRegSIDDec k lam t y = some x) ∧
          |regCodeRedundancy (k + regSIDBlocks lam t) lam (strictRegSIDCode k lam t) -
            (regSIDRedundancy lam t : ℝ) * Real.logb 2 ((k * lam : ℕ) : ℝ)| ≤ C) ∧
        (IsStrictRegSystematic (strictRegPIDEnc k lam t) ∧
          IsMPPIDCode (regProfile (k + regPIDBlocks lam t) lam) t (strictRegPIDCode k lam t) ∧
          (∀ (x : RegMultiPerm k lam) (y : List ℕ),
            y ∈ mpPIDDescendantsLe t (strictRegPIDEnc k lam t x).1 →
              strictRegPIDDec k lam t y = some x) ∧
          |regCodeRedundancy (k + regPIDBlocks lam t) lam (strictRegPIDCode k lam t) -
            (regPIDRedundancy lam t : ℝ) * Real.logb 2 ((k * lam : ℕ) : ℝ)| ≤ C) ∧
        (t < lam →
          regPIDRedundancy lam t = regSIDRedundancy lam t ∧
          regSIDRedundancy lam t = lam * ((5 * t + lam - 1) / lam) ∧
          ∃ (hblocks : regPIDBlocks lam t = regSIDBlocks lam t),
            (∀ x : RegMultiPerm k lam,
              strictRegCast (congrArg (k + ·) hblocks) (strictRegPIDEnc k lam t x) =
                strictRegSIDEnc k lam t x) ∧
            IsMPPIDCode (regProfile (k + regSIDBlocks lam t) lam) t (strictRegSIDCode k lam t) ∧
            (∀ c : RegMultiPerm (k + regSIDBlocks lam t) lam,
              mpPIDDescendantsLe t c.1 = (mpSIDDescendantsLe t c.1).image (List.map Fin.val))) := by
  refine ⟨strictRegThreshold lam t,
    regCodeRedundancyConst (max (regSIDBlocks lam t) (regPIDBlocks lam t)) lam, fun k hk ↦ ?_⟩
  have hk_pos : 1 ≤ k := by
    have := t_lt_of_strictRegThreshold hlam hk
    nlinarith
  have hsid_sys := isStrictRegSystematic_strictRegSIDEnc k lam t
  have hpid_sys := isStrictRegSystematic_strictRegPIDEnc k lam t
  have hsid_red :
      |regCodeRedundancy (k + regSIDBlocks lam t) lam (strictRegSIDCode k lam t) -
        (regSIDRedundancy lam t : ℝ) * Real.logb 2 ((k * lam : ℕ) : ℝ)| ≤
      regCodeRedundancyConst (max (regSIDBlocks lam t) (regPIDBlocks lam t)) lam := by
    rw [strictRegSIDCode_def, regSIDRedundancy_def, mul_comm lam (regSIDBlocks lam t)]
    exact (regCodeRedundancy_image_sub_le hk_pos hlam
        (isStrictRegSystematic_iff.mp hsid_sys).1).trans
      (regCodeRedundancyConst_mono (le_max_left _ _))
  have hpid_red :
      |regCodeRedundancy (k + regPIDBlocks lam t) lam (strictRegPIDCode k lam t) -
        (regPIDRedundancy lam t : ℝ) * Real.logb 2 ((k * lam : ℕ) : ℝ)| ≤
      regCodeRedundancyConst (max (regSIDBlocks lam t) (regPIDBlocks lam t)) lam := by
    rw [strictRegPIDCode_def, regPIDRedundancy_def, mul_comm lam (regPIDBlocks lam t)]
    exact (regCodeRedundancy_image_sub_le hk_pos hlam
        (isStrictRegSystematic_iff.mp hpid_sys).1).trans
      (regCodeRedundancyConst_mono (le_max_right _ _))
  have hsid_code := strictRegSIDCode_isMPSIDCode hlam ht hk
  refine ⟨⟨hsid_sys, hsid_code, fun x _ hy ↦ strictRegSIDDec_eq_some hlam ht hk x hy, hsid_red⟩,
    ⟨hpid_sys, strictRegPIDCode_isMPPIDCode hlam ht hk,
      fun x _ hy ↦ strictRegPIDDec_eq_some hlam ht hk x hy, hpid_red⟩, fun htl ↦ ?_⟩
  have h1 : lam ≠ 1 := by omega
  have hblocks : regPIDBlocks lam t = regSIDBlocks lam t := regPIDBlocks_of_lt h1 htl
  refine ⟨regPIDRedundancy_eq_regSIDRedundancy_of_lt ht htl,
    by rw [regSIDRedundancy_of_two_le (by omega)], hblocks, fun x ↦ ?_,
    (strictRegChannel_isMPPIDCode_iff_isMPSIDCode htl _).mpr hsid_code,
    fun c ↦ strictRegChannel_pidDescendantsLe_eq_image htl c⟩
  ext i
  rw [strictRegCast_apply, strictRegPIDEnc_def]
  simp only [h1, ↓reduceDIte, htl, strictRegCast_apply, finCongr_apply, Fin.val_cast]
  congr 1

/-- Illustrative $t = 2$ redundancy table (`multipermutation.tex:424-433`):
for $\lambda = 1$: $(R_{\mathrm{SID}}^{\mathrm{reg}}, R_{\mathrm{PID}}^{\mathrm{reg}}) = (8, 13)$;
for $\lambda = 2$: $(10, 12)$;
for all $\lambda \ge 3$: both equal $\lambda \lceil 10 / \lambda \rceil$
(with $\lambda = 3 \implies 12$ and $\lambda = 5 \implies 10$). -/
theorem strictReg_redundancy_table_two :
    regSIDRedundancy 1 2 = 8 ∧ regPIDRedundancy 1 2 = 13 ∧
    regSIDRedundancy 2 2 = 10 ∧ regPIDRedundancy 2 2 = 12 ∧
    (∀ lam : ℕ, 3 ≤ lam →
      regSIDRedundancy lam 2 = lam * ((10 + lam - 1) / lam) ∧
      regPIDRedundancy lam 2 = lam * ((10 + lam - 1) / lam)) ∧
    regSIDRedundancy 3 2 = 12 ∧ regPIDRedundancy 3 2 = 12 ∧
    regSIDRedundancy 5 2 = 10 ∧ regPIDRedundancy 5 2 = 10 := by
  refine ⟨?_, ?_, ?_, ?_, fun lam hlam ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp only [regSIDRedundancy_def, regSIDBlocks_def]; decide
  · simp only [regPIDRedundancy_def, regPIDBlocks_def, regEta_def]; decide
  · simp only [regSIDRedundancy_def, regSIDBlocks_def]; decide
  · simp only [regPIDRedundancy_def, regPIDBlocks_def, regEta_def]; decide
  · rw [regSIDRedundancy_of_two_le (by omega),
      regPIDRedundancy_eq_regSIDRedundancy_of_lt (by decide) (by omega),
      regSIDRedundancy_of_two_le (by omega)]
    exact ⟨rfl, rfl⟩
  · simp only [regSIDRedundancy_def, regSIDBlocks_def]; decide
  · simp only [regPIDRedundancy_def, regPIDBlocks_def, regSIDBlocks_def]; decide
  · simp only [regSIDRedundancy_def, regSIDBlocks_def]; decide
  · simp only [regPIDRedundancy_def, regPIDBlocks_def, regSIDBlocks_def]; decide

/-- Concrete non-vacuity check for `strict_regular_multiperm_codes`: at $t = 2$ and
$\lambda = 3 > t$ with sufficiently large $k \ge 2$, the strictly $3$-regular message space has size
$> 1$, the SID and PID redundancy parameters both stabilize to $12$, the two encoders agree, and
both codebooks have size $> 1$ and correct $2$ PIDs. -/
theorem strict_regular_multiperm_nonvacuous :
    ∃ (k : ℕ) (C : ℝ),
      2 ≤ k ∧
      regSIDRedundancy 3 2 = 12 ∧
      regPIDRedundancy 3 2 = 12 ∧
      1 < (strictRegSIDCode k 3 2).card ∧
      1 < (strictRegPIDCode k 3 2).card ∧
      IsStrictRegSystematic (strictRegSIDEnc k 3 2) ∧
      IsStrictRegSystematic (strictRegPIDEnc k 3 2) ∧
      IsMPSIDCode (regProfile (k + regSIDBlocks 3 2) 3) 2 (strictRegSIDCode k 3 2) ∧
      IsMPPIDCode (regProfile (k + regPIDBlocks 3 2) 3) 2 (strictRegPIDCode k 3 2) ∧
      IsMPPIDCode (regProfile (k + regSIDBlocks 3 2) 3) 2 (strictRegSIDCode k 3 2) ∧
      |regCodeRedundancy (k + regSIDBlocks 3 2) 3 (strictRegSIDCode k 3 2) -
        12 * Real.logb 2 ((k * 3 : ℕ) : ℝ)| ≤ C := by
  obtain ⟨K₀, C, hmain⟩ :=
    strict_regular_multiperm_codes (t := 2) (lam := 3) (by decide) (by decide)
  let k := max 2 K₀
  have hk2 : 2 ≤ k := le_max_left 2 K₀
  have hk0 : K₀ ≤ k := le_max_right 2 K₀
  have h1lt : 1 < k := by omega
  obtain ⟨hsid, hpid, hcoinc⟩ := hmain k hk0
  have hgt : 1 < Fintype.card (RegMultiPerm k 3) := by
    let p₀ : Fin (profileLen (regProfile k 3)) := ⟨0, by rw [profileLen_regProfile]; omega⟩
    let p₁ : Fin (profileLen (regProfile k 3)) := ⟨3, by rw [profileLen_regProfile]; omega⟩
    let x₀ : RegMultiPerm k 3 := ⟨blockOf (regProfile k 3), symCount_blockOf (regProfile k 3)⟩
    let x₁ : RegMultiPerm k 3 :=
      ⟨blockOf (regProfile k 3) ∘ Equiv.swap p₀ p₁,
        fun a ↦ (symCount_comp_perm _ _ _).trans (symCount_blockOf (regProfile k 3) a)⟩
    have hb0 : blockStart (regProfile k 3) ⟨0, by omega⟩ = 0 := by
      rw [blockStart_def]
      have hemp : (Finset.univ.filter fun b : Fin k ↦ b < ⟨0, by omega⟩) = ∅ := by
        ext b; simp [Fin.lt_def]
      simp [hemp]
    have hb1 : blockStart (regProfile k 3) ⟨1, h1lt⟩ = 3 := by
      rw [blockStart_def]
      have hsing : (Finset.univ.filter fun b : Fin k ↦ b < ⟨1, h1lt⟩) = {⟨0, by omega⟩} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.lt_def, Fin.ext_iff]
        omega
      simp [hsing, regProfile_apply]
    have hx₀0 : blockOf (regProfile k 3) p₀ = ⟨0, by omega⟩ := by
      rw [blockOf_eq_iff, blockEnd_def, hb0, regProfile_apply]
      exact ⟨le_rfl, by dsimp [p₀]; omega⟩
    have hx₀1 : blockOf (regProfile k 3) p₁ = ⟨1, h1lt⟩ := by
      rw [blockOf_eq_iff, blockEnd_def, hb1, regProfile_apply]
      exact ⟨by dsimp [p₁]; omega, by dsimp [p₁]; omega⟩
    have hne : x₀ ≠ x₁ := fun heq ↦ by
      have hval := congrArg (fun x : RegMultiPerm k 3 ↦ (x.1 p₀).val) heq
      change (blockOf (regProfile k 3) p₀).val = (blockOf (regProfile k 3) p₁).val at hval
      rw [hx₀0, hx₀1] at hval
      dsimp only at hval
      omega
    exact Fintype.one_lt_card_iff.mpr ⟨x₀, x₁, hne⟩
  have hsid_card : 1 < (strictRegSIDCode k 3 2).card := by
    rw [strictRegSIDCode_def,
      Finset.card_image_of_injective _ (isStrictRegSystematic_iff.mp hsid.1).1, Finset.card_univ]
    exact hgt
  have hpid_card : 1 < (strictRegPIDCode k 3 2).card := by
    rw [strictRegPIDCode_def,
      Finset.card_image_of_injective _ (isStrictRegSystematic_iff.mp hpid.1).1, Finset.card_univ]
    exact hgt
  obtain ⟨_, _, _, _, hsid_pid, _⟩ := hcoinc (by decide)
  have hsid12 : regSIDRedundancy 3 2 = 12 := by
    simp only [regSIDRedundancy_def, regSIDBlocks_def]; decide
  have hpid12 : regPIDRedundancy 3 2 = 12 := by
    simp only [regPIDRedundancy_def, regPIDBlocks_def, regSIDBlocks_def]; decide
  have hred := hsid.2.2.2
  have h12 : ((regSIDRedundancy 3 2 : ℕ) : ℝ) = 12 := by exact_mod_cast hsid12
  rw [h12] at hred
  exact ⟨k, C, hk2, hsid12, hpid12, hsid_card, hpid_card, hsid.1, hpid.1, hsid.2.1, hpid.2.1,
    hsid_pid, hred⟩

end Papers.arxiv_2609_37578
