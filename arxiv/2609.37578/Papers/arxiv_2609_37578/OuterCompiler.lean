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
public import Papers.arxiv_2609_37578.OuterChannel
public import Papers.arxiv_2609_37578.OuterCode
public import Papers.arxiv_2609_37578.SystematicPID
public import Papers.arxiv_2609_37578.SystematicSID
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_37578.MultipermBase
import Papers.arxiv_2609_37578.MultipermInner

/-!
# Universal Systematic Outer-Code Compiler and Single-Deletion Codes

Formalizes Section 6.1 (`subsec:comparison-outer-framework`), including the universal outer-code
systematic compiler and Corollary `cor:single-deletion-systematic`, of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- `PermDelModel`, `IsPermDelCode`: unified permutation deletion model selector (`sid` / `pid`) and
  model-parametric $t$-deletion code predicate (`subsec:comparison-outer-framework`).
- `compilerOuterVec`, `compilerEnc`, `compilerCode`, `compilerSIDDec`, `compilerPIDDec`,
  `compilerSIDDec_eq_some`, `compilerPIDDec_eq_some`, `compilerCode_isPermDelCode`,
  `compilerMinMarkers`, `compilerThreshold`, `compilerRedundancyConst`,
  `systematic_outer_compiler`: universal systematic outer-code compiler transforming any indexed
  inner syndrome partition into a full-systematic $t$-deletion-correcting code with redundancy
  $r \log_2 n + O_r(1)$ (`eq:comparison-generic-inner`–`eq:comparison-redundancy`).
- `singleDelPIDSpaceCard`, `singleDelPIDIdx`, `singleDelPIDEnc`, `singleDelPIDCode`,
  `singleDelPIDDec`, `singleDelSIDSyndrome`, `singleDelSIDSpaceCard`, `singleDelSIDIdx`,
  `singleDelSIDEnc`, `singleDelSIDCode`, `singleDelSIDDec`, `singleDelThreshold`,
  `single_deletion_systematic_codes`: single-deletion full-systematic codes using $r = 4$ markers
  ($4 \log_2 n + O(1)$ bits) for PIDs and $r = 3$ markers ($3 \log_2 n + O(1)$ bits) for SIDs
  (`cor:single-deletion-systematic`).

## Source correspondence

- `main_paper/comparison.tex` (`sec:comparison`, `subsec:comparison-outer-framework`,
  `eq:comparison-generic-inner`, `eq:comparison-outer-size`, `eq:comparison-generic-encoder`,
  `eq:comparison-capacity-condition`, `eq:comparison-redundancy`,
  `cor:single-deletion-systematic`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37578

/-! ### 0. Private Helpers -/

private lemma nat_mul_add_eq_iff {q a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < q) (hb₂ : b₂ < q) :
    a₁ * q + b₁ = a₂ * q + b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · have := Nat.mul_le_mul_right q hlt; rw [Nat.succ_mul] at this; omega
    · exact heq
    · have := Nat.mul_le_mul_right q hgt; rw [Nat.succ_mul] at this; omega
  exact ⟨ha, by rw [ha] at h; omega⟩

private def zmodPairFin (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) : Fin (q ^ 2) :=
  ⟨p.1.val * q + p.2.val, by nlinarith [ZMod.val_lt p.1, ZMod.val_lt p.2]⟩

private lemma zmodPairFin_injective (q : ℕ) [NeZero q] :
    Function.Injective (zmodPairFin q) := fun p₁ p₂ h ↦ by
  obtain ⟨h1, h2⟩ := (nat_mul_add_eq_iff (ZMod.val_lt p₁.2) (ZMod.val_lt p₂.2)).mp
    (congrArg Fin.val h)
  exact Prod.ext (ZMod.val_injective q h1) (ZMod.val_injective q h2)

/-! ### 1. Universal Outer-Code Systematic Compiler (`subsec:comparison-outer-framework`) -/

/-- Permutation deletion channel model selector $\mathsf{x} \in \{\mathrm{SID}, \mathrm{PID}\}$
(`subsec:comparison-outer-framework`). -/
inductive PermDelModel : Type
  | sid
  | pid
  deriving DecidableEq

/-- Model-parametric $t$-deletion-correcting permutation code predicate on $\mathcal{S}_m$:
equals `IsSIDCode t C` for `.sid` and `IsPIDCode t C` for `.pid`. -/
def IsPermDelCode (model : PermDelModel) {m : ℕ} (t : ℕ)
    (C : Finset (Equiv.Perm (Fin m))) : Prop :=
  match model with
  | .sid => IsSIDCode t C
  | .pid => IsPIDCode t C

lemma isPermDelCode_def (model : PermDelModel) {m : ℕ} (t : ℕ)
    (C : Finset (Equiv.Perm (Fin m))) :
    IsPermDelCode model t C =
      match model with
      | .sid => IsSIDCode t C
      | .pid => IsPIDCode t C := by rfl

@[simp]
lemma isPermDelCode_sid {m : ℕ} (t : ℕ) (C : Finset (Equiv.Perm (Fin m))) :
    IsPermDelCode .sid t C ↔ IsSIDCode t C := by rfl

@[simp]
lemma isPermDelCode_pid {m : ℕ} (t : ℕ) (C : Finset (Equiv.Perm (Fin m))) :
    IsPermDelCode .pid t C ↔ IsPIDCode t C := by rfl

private lemma isPermDelCode_fiber_of_eq_iff (model : PermDelModel) {n t M : ℕ}
    {α : Type*} [DecidableEq α] (syn : Equiv.Perm (Fin n) → α)
    (κ : Equiv.Perm (Fin n) → Fin M)
    (heq : ∀ μ ν : Equiv.Perm (Fin n), κ μ = κ ν ↔ syn μ = syn ν)
    (hsyn : ∀ a : α, IsPermDelCode model t (Finset.univ.filter fun μ ↦ syn μ = a))
    (j : Fin M) :
    IsPermDelCode model t (Finset.univ.filter fun μ ↦ κ μ = j) := by
  by_cases hne : (Finset.univ.filter fun μ : Equiv.Perm (Fin n) ↦ κ μ = j).Nonempty
  · obtain ⟨μ₀, hμ₀⟩ := hne
    have hj : κ μ₀ = j := (Finset.mem_filter.mp hμ₀).2
    have hset : (Finset.univ.filter fun μ : Equiv.Perm (Fin n) ↦ κ μ = j) =
        Finset.univ.filter fun μ ↦ syn μ = syn μ₀ := by
      ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hj, heq]
    rw [hset]
    exact hsyn (syn μ₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    cases model
    · rw [isPermDelCode_sid, isSIDCode_iff]; simp
    · rw [isPermDelCode_pid, isPIDCode_iff]; simp

/-- Outer marker vector $z = \mathrm{unrank}_{\mathcal{A}_{n,r,t}}(\widetilde{\kappa}(\mu))$
associated to an indexed inner syndrome `κ : Equiv.Perm (Fin n) → Fin M`
(`eq:comparison-generic-encoder`). -/
noncomputable def compilerOuterVec (n r t : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M)
    (μ : Equiv.Perm (Fin n)) : Fin r → Fin (n + 1) :=
  if hq : (κ μ).val < (outerCodeClass n r t).card then
    unrankOuterVec (outerCodeClass n r t) (κ μ).val hq
  else fun _ ↦ 0

lemma compilerOuterVec_def (n r t : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M)
    (μ : Equiv.Perm (Fin n)) :
    compilerOuterVec n r t κ μ =
      if hq : (κ μ).val < (outerCodeClass n r t).card then
        unrankOuterVec (outerCodeClass n r t) (κ μ).val hq
      else fun _ ↦ 0 := by rfl

/-- Universal outer-framework systematic encoder
$\widetilde{\mathrm{Enc}}_{n,r,t}(\mu) = \mathrm{Int}_z(\mu) \in \mathcal{S}_{n+r}$
(`eq:comparison-generic-encoder`). -/
noncomputable def compilerEnc (n r t : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M)
    (μ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + r)) :=
  interleavePerm (compilerOuterVec n r t κ μ) μ

lemma compilerEnc_def (n r t : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M) :
    compilerEnc n r t κ = fun μ ↦ interleavePerm (compilerOuterVec n r t κ μ) μ := by rfl

@[simp]
lemma compilerEnc_apply (n r t : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M)
    (μ : Equiv.Perm (Fin n)) :
    compilerEnc n r t κ μ = interleavePerm (compilerOuterVec n r t κ μ) μ := by rfl

/-- Codebook $\mathrm{im}(\widetilde{\mathrm{Enc}}_{n,r,t}) \subseteq \mathcal{S}_{n+r}$ produced
by the universal systematic outer compiler (`eq:comparison-generic-encoder`). -/
noncomputable def compilerCode (n r t : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M) :
    Finset (Equiv.Perm (Fin (n + r))) :=
  Finset.univ.image (compilerEnc n r t κ)

lemma compilerCode_def (n r t : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M) :
    compilerCode n r t κ = Finset.univ.image (compilerEnc n r t κ) := by rfl

/-- For any indexed inner mapping `κ`, `compilerEnc n r t κ` is full-systematic
(`eq:comparison-generic-encoder`). -/
theorem isFullSystematic_compilerEnc (n r t : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M) :
    IsFullSystematic (compilerEnc n r t κ) := by
  rw [compilerEnc_def]
  exact isFullSystematic_interleavePerm (compilerOuterVec n r t κ)

/-- `compilerEnc n r t κ` is injective on $\mathcal{S}_n$. -/
theorem compilerEnc_injective (n r t : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M) :
    Function.Injective (compilerEnc n r t κ) :=
  (isFullSystematic_compilerEnc n r t κ).1

/-- When $M \le |\mathcal{A}_{n,r,t}|$, every `compilerOuterVec n r t κ μ` lies in
$\mathcal{A}_{n,r,t}$. -/
theorem compilerOuterVec_mem {n r t M : ℕ} (hM : M ≤ (outerCodeClass n r t).card)
    (κ : Equiv.Perm (Fin n) → Fin M) (μ : Equiv.Perm (Fin n)) :
    compilerOuterVec n r t κ μ ∈ outerCodeClass n r t := by
  have hlt : (κ μ).val < (outerCodeClass n r t).card := lt_of_lt_of_le (κ μ).isLt hM
  rw [compilerOuterVec_def]
  simp only [hlt, ↓reduceDIte]
  exact unrankOuterVec_mem _ _ _

/-- When $M \le |\mathcal{A}_{n,r,t}|$, the lexicographic rank of `compilerOuterVec n r t κ μ`
in $\mathcal{A}_{n,r,t}$ equals `(κ μ).val`. -/
theorem rankOuterVec_compilerOuterVec {n r t M : ℕ} (hM : M ≤ (outerCodeClass n r t).card)
    (κ : Equiv.Perm (Fin n) → Fin M) (μ : Equiv.Perm (Fin n)) :
    rankOuterVec (outerCodeClass n r t) (compilerOuterVec n r t κ μ) = (κ μ).val := by
  have hlt : (κ μ).val < (outerCodeClass n r t).card := lt_of_lt_of_le (κ μ).isLt hM
  rw [compilerOuterVec_def]
  simp only [hlt, ↓reduceDIte]
  exact rankOuterVec_unrankOuterVec _ _ _

/-- Universal systematic SID decoder associated to `compilerEnc n r t κ`: projects the received
sequence to $\mathcal{T}_{\le t}$, looks up $z \in \mathcal{A}_{n,r,t}$ to recover the syndrome
index $j = \kappa(\mu)$, and finds the unique message in fiber $j$ consistent with $y|_{[n]}$. -/
noncomputable def compilerSIDDec (n r t : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M)
    (y : List (Fin (n + r))) : Option (Equiv.Perm (Fin n)) :=
  match outerDictLookup t (outerCodeClass n r t)
      (sidOuterProject n r (permToStableOuter n r y)) with
  | none => none
  | some z =>
    let q := rankOuterVec (outerCodeClass n r t) z
    if hq : q < M then
      (permList n).find? fun μ' ↦
        decide (extractDataSID n r y ∈ sidDescendantsLe t μ' ∧ κ μ' = ⟨q, hq⟩)
    else none

lemma compilerSIDDec_def (n r t : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M)
    (y : List (Fin (n + r))) :
    compilerSIDDec n r t κ y =
      match outerDictLookup t (outerCodeClass n r t)
          (sidOuterProject n r (permToStableOuter n r y)) with
      | none => none
      | some z =>
        let q := rankOuterVec (outerCodeClass n r t) z
        if hq : q < M then
          (permList n).find? fun μ' ↦
            decide (extractDataSID n r y ∈ sidDescendantsLe t μ' ∧ κ μ' = ⟨q, hq⟩)
        else none := by rfl

/-- Universal systematic PID decoder associated to `compilerEnc n r t κ`: projects $y$ via
$\Theta_n$, looks up $z \in \mathcal{A}_{n,r,t}$ to recover $j = \kappa(\mu)$, and searches over
deleted-data counts $\delta \le d$ and candidate messages in fiber $j$. -/
noncomputable def compilerPIDDec (n r t d : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M)
    (y : Equiv.Perm (Fin (n + r - d))) : Option (Equiv.Perm (Fin n)) :=
  match outerDictLookup t (outerCodeClass n r t) (thetaProj n y) with
  | none => none
  | some z =>
    let q := rankOuterVec (outerCodeClass n r t) z
    if hq : q < M then
      (List.range (d + 1)).findSome? fun δ ↦ (permList n).find? fun μ' ↦
        decide (extractLowSubseq (n + r - d) (n - δ) y ∈ pidDescendantsExact δ μ' ∧
          κ μ' = ⟨q, hq⟩ ∧ y ∈ pidDescendantsExact d (interleavePerm z μ'))
    else none

lemma compilerPIDDec_def (n r t d : ℕ) {M : ℕ} (κ : Equiv.Perm (Fin n) → Fin M)
    (y : Equiv.Perm (Fin (n + r - d))) :
    compilerPIDDec n r t d κ y =
      match outerDictLookup t (outerCodeClass n r t) (thetaProj n y) with
      | none => none
      | some z =>
        let q := rankOuterVec (outerCodeClass n r t) z
        if hq : q < M then
          (List.range (d + 1)).findSome? fun δ ↦ (permList n).find? fun μ' ↦
            decide (extractLowSubseq (n + r - d) (n - δ) y ∈ pidDescendantsExact δ μ' ∧
              κ μ' = ⟨q, hq⟩ ∧ y ∈ pidDescendantsExact d (interleavePerm z μ'))
        else none := by rfl

/-- Exact recovery of `compilerSIDDec` for any $t$-SID-correcting inner syndrome partition when
$2t \le r$ and $M \le |\mathcal{A}_{n,r,t}|$ (`subsec:comparison-outer-framework`). -/
theorem compilerSIDDec_eq_some {n r t M : ℕ} (hr : 2 * t ≤ r)
    (hM : M ≤ (outerCodeClass n r t).card) (κ : Equiv.Perm (Fin n) → Fin M)
    (hκ : ∀ j : Fin M, IsSIDCode t (Finset.univ.filter fun μ ↦ κ μ = j))
    (μ : Equiv.Perm (Fin n)) {y : List (Fin (n + r))}
    (hy : y ∈ sidDescendantsLe t (compilerEnc n r t κ μ)) :
    compilerSIDDec n r t κ y = some μ := by
  set z := compilerOuterVec n r t κ μ
  have hy_int : y ∈ sidDescendantsLe t (interleavePerm z μ) := by
    rwa [compilerEnc_apply] at hy
  have hz_mem : z ∈ outerCodeClass n r t := compilerOuterVec_mem hM κ μ
  have hlookup : outerDictLookup t (outerCodeClass n r t)
      (sidOuterProject n r (permToStableOuter n r y)) = some z :=
    outerDictLookup_outerCodeClass_eq_some hr hz_mem
      (sidOuterProject_permToStableOuter_mem z μ hy_int)
  have hrank : rankOuterVec (outerCodeClass n r t) z = (κ μ).val :=
    rankOuterVec_compilerOuterVec hM κ μ
  have hq_lt : rankOuterVec (outerCodeClass n r t) z < M := by rw [hrank]; exact (κ μ).isLt
  have hj_eq : (⟨rankOuterVec (outerCodeClass n r t) z, hq_lt⟩ : Fin M) = κ μ := Fin.ext hrank
  have hxμ : extractDataSID n r y ∈ sidDescendantsLe t μ :=
    extractDataSID_mem_sidDescendantsLe z μ hy_int
  have hisSome : ((permList n).find? fun μ' ↦
      decide (extractDataSID n r y ∈ sidDescendantsLe t μ' ∧ κ μ' = κ μ)).isSome = true :=
    List.find?_isSome.mpr ⟨μ, mem_permList n μ, decide_eq_true ⟨hxμ, rfl⟩⟩
  obtain ⟨μ', hμ'⟩ := Option.isSome_iff_exists.mp hisSome
  have hdec := List.find?_some hμ'
  have hprop : extractDataSID n r y ∈ sidDescendantsLe t μ' ∧ κ μ' = κ μ :=
    of_decide_eq_true hdec
  have heq : μ' = μ := by
    by_contra hne
    exact Finset.disjoint_left.mp
      ((isSIDCode_iff.mp (hκ (κ μ)))
        μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprop.2⟩)
        μ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hne) hprop.1 hxμ
  rw [compilerSIDDec_def, hlookup]
  simp only [hq_lt, ↓reduceDIte, hj_eq]
  rwa [heq] at hμ'

/-- Exact recovery of `compilerPIDDec` for any $t$-PID-correcting inner syndrome partition when
$2t \le r$, $d \le t$, and $M \le |\mathcal{A}_{n,r,t}|$ (`subsec:comparison-outer-framework`). -/
theorem compilerPIDDec_eq_some {n r t d M : ℕ} (hr : 2 * t ≤ r) (hd : d ≤ t)
    (hM : M ≤ (outerCodeClass n r t).card) (κ : Equiv.Perm (Fin n) → Fin M)
    (hκ : ∀ j : Fin M, IsPIDCode t (Finset.univ.filter fun μ ↦ κ μ = j))
    (μ : Equiv.Perm (Fin n)) {y : Equiv.Perm (Fin (n + r - d))}
    (hy : y ∈ pidDescendantsExact d (compilerEnc n r t κ μ)) :
    compilerPIDDec n r t d κ y = some μ := by
  set z := compilerOuterVec n r t κ μ
  have hy_int : y ∈ pidDescendantsExact d (interleavePerm z μ) := by
    rwa [compilerEnc_apply] at hy
  have hz_mem : z ∈ outerCodeClass n r t := compilerOuterVec_mem hM κ μ
  have hlookup : outerDictLookup t (outerCodeClass n r t) (thetaProj n y) = some z :=
    outerDictLookup_outerCodeClass_eq_some hr hz_mem (thetaProj_mem_projectedOuterSet hd z μ hy_int)
  have hrank : rankOuterVec (outerCodeClass n r t) z = (κ μ).val :=
    rankOuterVec_compilerOuterVec hM κ μ
  have hq_lt : rankOuterVec (outerCodeClass n r t) z < M := by rw [hrank]; exact (κ μ).isLt
  have hj_eq : (⟨rankOuterVec (outerCodeClass n r t) z, hq_lt⟩ : Fin M) = κ μ := Fin.ext hrank
  let f : ℕ → Option (Equiv.Perm (Fin n)) := fun δ ↦ (permList n).find? fun μ' ↦
    decide (extractLowSubseq (n + r - d) (n - δ) y ∈ pidDescendantsExact δ μ' ∧
      κ μ' = κ μ ∧ y ∈ pidDescendantsExact d (interleavePerm z μ'))
  rw [compilerPIDDec_def, hlookup]
  simp only [hq_lt, ↓reduceDIte, hj_eq]
  change (List.range (d + 1)).findSome? f = some μ
  obtain ⟨I, hI, hIeq⟩ := mem_pidDescendantsExact_iff.mp hy_int
  let δ₀ := I.card - (deletedMarkers z I).card
  have hδ₀_lt : δ₀ < d + 1 := Nat.lt_succ_of_le ((Nat.sub_le _ _).trans_eq hI)
  have hxδ₀ : extractLowSubseq (n + r - d) (n - δ₀) y ∈ pidDescendantsExact δ₀ μ :=
    extractLowSubseq_mem_pidDescendantsExact_of_interleave z μ hI hIeq le_rfl
      (card_survivingData_eq z I).2
  obtain ⟨μ₀, hμ₀⟩ := Option.isSome_iff_exists.mp (show (f δ₀).isSome = true from
    List.find?_isSome.mpr ⟨μ, mem_permList n μ, decide_eq_true ⟨hxδ₀, rfl, hy_int⟩⟩)
  obtain ⟨μ', hμ'⟩ := Option.isSome_iff_exists.mp (List.findSome?_isSome_iff.mpr
    ⟨δ₀, List.mem_range.mpr hδ₀_lt, hμ₀ ▸ Option.isSome_some⟩)
  obtain ⟨δ, _, hδ'⟩ := List.exists_of_findSome?_eq_some hμ'
  have hdec := List.find?_some hδ'
  have hprop : extractLowSubseq (n + r - d) (n - δ) y ∈ pidDescendantsExact δ μ' ∧
      κ μ' = κ μ ∧ y ∈ pidDescendantsExact d (interleavePerm z μ') :=
    of_decide_eq_true hdec
  obtain ⟨w, hw', hw⟩ := common_pid_descendant_of_interleave hd hprop.2.2 hy_int
  have heq : μ' = μ := by
    by_contra hne
    exact Finset.disjoint_left.mp
      ((isPIDCode_iff.mp (hκ (κ μ)))
        μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprop.2.1⟩)
        μ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hne) hw' hw
  rwa [heq] at hμ'

/-- **Universal Outer Compiler Error Correction** (`subsec:comparison-outer-framework`):
for any deletion model $\mathsf{x} \in \{\mathrm{SID}, \mathrm{PID}\}$, $2t \le r$,
$M \le |\mathcal{A}_{n,r,t}|$, and any $\kappa : \mathcal{S}_n \to \mathrm{Fin}\,M$ whose syndrome
fibers each correct up to $t$ $\mathsf{x}$-deletions, `compilerCode n r t κ` corrects up to $t$
$\mathsf{x}$-deletions. -/
theorem compilerCode_isPermDelCode (model : PermDelModel) {n r t M : ℕ}
    (hr : 2 * t ≤ r) (hM : M ≤ (outerCodeClass n r t).card)
    (κ : Equiv.Perm (Fin n) → Fin M)
    (hκ : ∀ j : Fin M, IsPermDelCode model t (Finset.univ.filter fun μ ↦ κ μ = j)) :
    IsPermDelCode model t (compilerCode n r t κ) := by
  rw [compilerCode_def]
  cases model with
  | sid =>
    rw [isPermDelCode_sid, isSIDCode_iff]
    intro π hπ σ hσ hne
    obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp hπ
    obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp hσ
    rw [Finset.disjoint_left]
    intro y hyμ hyν
    have hκ' : ∀ j : Fin M, IsSIDCode t (Finset.univ.filter fun μ ↦ κ μ = j) := fun j ↦
      (isPermDelCode_sid t _).mp (hκ j)
    have h1 := compilerSIDDec_eq_some hr hM κ hκ' μ hyμ
    have h2 := compilerSIDDec_eq_some hr hM κ hκ' ν hyν
    exact hne (congrArg (compilerEnc n r t κ) (Option.some.inj (h1.symm.trans h2)))
  | pid =>
    rw [isPermDelCode_pid, isPIDCode_iff]
    intro π hπ σ hσ hne
    obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp hπ
    obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp hσ
    rw [Finset.disjoint_left]
    intro p hpμ hpν
    obtain ⟨d₁, hd₁, hlen₁, hy₁⟩ := mem_pidDescendantsLe_iff.mp hpμ
    obtain ⟨d₂, _, hlen₂, hy₂⟩ := mem_pidDescendantsLe_iff.mp hpν
    obtain rfl : d₁ = d₂ := by omega
    have hκ' : ∀ j : Fin M, IsPIDCode t (Finset.univ.filter fun μ ↦ κ μ = j) := fun j ↦
      (isPermDelCode_pid t _).mp (hκ j)
    have h1 := compilerPIDDec_eq_some hr hd₁ hM κ hκ' μ hy₁
    have h2 := compilerPIDDec_eq_some hr hd₁ hM κ hκ' ν hy₂
    exact hne (congrArg (compilerEnc n r t κ) (Option.some.inj (h1.symm.trans h2)))

/-- Minimal marker count $r = \max\{2t, a_{\mathrm{in}} + t + 1\}$ satisfying the compiler capacity
condition $r \ge 2t$ and $r - t > a_{\mathrm{in}}$ (`eq:comparison-capacity-condition`). -/
def compilerMinMarkers (t a : ℕ) : ℕ :=
  max (2 * t) (a + t + 1)

lemma compilerMinMarkers_def (t a : ℕ) :
    compilerMinMarkers t a = max (2 * t) (a + t + 1) := by rfl

lemma two_mul_le_compilerMinMarkers (t a : ℕ) : 2 * t ≤ compilerMinMarkers t a := by
  rw [compilerMinMarkers_def]
  exact le_max_left _ _

lemma lt_compilerMinMarkers_sub (t a : ℕ) : a < compilerMinMarkers t a - t := by
  rw [compilerMinMarkers_def]
  have : a + t + 1 ≤ max (2 * t) (a + t + 1) := le_max_right _ _
  omega

lemma compilerMinMarkers_le_iff {r t a : ℕ} :
    compilerMinMarkers t a ≤ r ↔ 2 * t ≤ r ∧ a < r - t := by
  rw [compilerMinMarkers_def]
  omega

/-- Threshold $C_{\mathrm{in}} B_{r,t} Q_{r,t} - 1$ guaranteeing
$C_{\mathrm{in}} (n + 1)^{a_{\mathrm{in}}} \le |\mathcal{A}_{n,r,t}|$ whenever $t \le r$ and
$a_{\mathrm{in}} < r - t$ (`eq:comparison-outer-size`, `eq:comparison-capacity-condition`). -/
def compilerThreshold (r t c : ℕ) : ℕ :=
  c * outerColorCount r t * outerMomentConst r t - 1

lemma compilerThreshold_def (r t c : ℕ) :
    compilerThreshold r t c = c * outerColorCount r t * outerMomentConst r t - 1 := by rfl

/-- Explicit $O_r(1)$ redundancy constant $\sum_{j=0}^{r-1} \log_2(j + 2)$ for an $r$-marker
full-systematic permutation encoder (`eq:comparison-redundancy`). -/
noncomputable def compilerRedundancyConst (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range r, Real.logb 2 ((j + 2 : ℕ) : ℝ)

lemma compilerRedundancyConst_def (r : ℕ) :
    compilerRedundancyConst r = ∑ j ∈ Finset.range r, Real.logb 2 ((j + 2 : ℕ) : ℝ) := by rfl

/-- Capacity condition (`eq:comparison-capacity-condition`): if $t \le r$,
$a_{\mathrm{in}} < r - t$, $M \le C_{\mathrm{in}} (n + 1)^{a_{\mathrm{in}}}$, and
$n \ge C_{\mathrm{in}} B_{r,t} Q_{r,t} - 1$, then $M \le |\mathcal{A}_{n,r,t}|$. -/
theorem compiler_capacity_le_card_outerCodeClass {n r t a c M : ℕ}
    (ht : t ≤ r) (ha : a < r - t) (hM : M ≤ c * (n + 1) ^ a)
    (hn : compilerThreshold r t c ≤ n) :
    M ≤ (outerCodeClass n r t).card := by
  rw [compilerThreshold_def] at hn
  set B := outerColorCount r t
  set Q := outerMomentConst r t
  have hBQ : 0 < B * Q := Nat.mul_pos (outerColorCount_pos r t) (outerMomentConst_pos r t)
  have hcBQ : c * B * Q ≤ n + 1 := by omega
  refine Nat.le_of_mul_le_mul_left ?_ hBQ
  calc B * Q * M
      ≤ B * Q * (c * (n + 1) ^ a) := Nat.mul_le_mul_left _ hM
    _ = (c * B * Q) * (n + 1) ^ a := by ring
    _ ≤ (n + 1) * (n + 1) ^ a := Nat.mul_le_mul_right _ hcBQ
    _ = (n + 1) ^ (a + 1) := (pow_succ' (n + 1) a).symm
    _ ≤ (n + 1) ^ (r - t) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    _ ≤ B * Q * (outerCodeClass n r t).card := card_outerCodeClass_ge_nat ht

/-- Non-asymptotic redundancy bound for `compilerCode n r t κ` (`eq:comparison-redundancy`). -/
theorem compilerCode_redundancy_bound {n r t M : ℕ} (hn : 1 ≤ n)
    (κ : Equiv.Perm (Fin n) → Fin M) :
    |codeRedundancy (n + r) (compilerCode n r t κ) - (r : ℝ) * Real.logb 2 (n : ℝ)| ≤
      compilerRedundancyConst r := by
  rw [compilerCode_def, codeRedundancy_image_eq_encoderRedundancy (compilerEnc_injective n r t κ),
    compilerRedundancyConst_def]
  obtain ⟨hlo, hhi⟩ := encoderRedundancy_bounds (n := n) (r := r) hn
  have hC : 0 ≤ ∑ j ∈ Finset.range r, Real.logb 2 ((j + 2 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun j _ ↦
      Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ j + 2 by omega))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Universal Systematic Outer Compiler Theorem** (`subsec:comparison-outer-framework`,
`eq:comparison-generic-inner`–`eq:comparison-redundancy`):
for any model $\mathsf{x} \in \{\mathrm{SID}, \mathrm{PID}\}$, marker count $r \ge 2t$ with
$a_{\mathrm{in}} < r - t$, and any family of indexed inner syndromes
$\kappa_n : \mathcal{S}_n \to \mathrm{Fin}\,M_n$ whose cardinality satisfies
$M_n \le C_{\mathrm{in}} (n + 1)^{a_{\mathrm{in}}}$ and whose fibers correct up to $t$
$\mathsf{x}$-deletions for $n \ge N_{\mathrm{in}}$, the compiled codes satisfy
$M_n \le |\mathcal{A}_{n,r,t}|$, are full-systematic, correct up to $t$ $\mathsf{x}$-deletions, and
achieve redundancy $r \log_2 n + O_r(1)$ for all $n \ge \max\{1, N_{\mathrm{in}},
C_{\mathrm{in}} B_{r,t} Q_{r,t} - 1\}$. -/
theorem systematic_outer_compiler (model : PermDelModel) {r t a c N_in : ℕ}
    (hr : 2 * t ≤ r) (ha : a < r - t)
    {M : ℕ → ℕ} (κ : ∀ n, Equiv.Perm (Fin n) → Fin (M n))
    (hM : ∀ n, N_in ≤ n → M n ≤ c * (n + 1) ^ a)
    (hκ : ∀ n, N_in ≤ n → ∀ j : Fin (M n),
      IsPermDelCode model t (Finset.univ.filter fun μ ↦ κ n μ = j)) :
    ∀ n, max (max 1 N_in) (compilerThreshold r t c) ≤ n →
      M n ≤ (outerCodeClass n r t).card ∧
      IsFullSystematic (compilerEnc n r t (κ n)) ∧
      IsPermDelCode model t (compilerCode n r t (κ n)) ∧
      |codeRedundancy (n + r) (compilerCode n r t (κ n)) -
        (r : ℝ) * Real.logb 2 (n : ℝ)| ≤ compilerRedundancyConst r := by
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N_in) (le_trans (le_max_left _ _) hn)
  have hn_in : N_in ≤ n := le_trans (le_max_right 1 N_in) (le_trans (le_max_left _ _) hn)
  have hth : compilerThreshold r t c ≤ n := le_trans (le_max_right _ _) hn
  have hcap : M n ≤ (outerCodeClass n r t).card :=
    compiler_capacity_le_card_outerCodeClass (by omega) ha (hM n hn_in) hth
  exact ⟨hcap, isFullSystematic_compilerEnc n r t (κ n),
    compilerCode_isPermDelCode model hr hcap (κ n) (hκ n hn_in),
    compilerCode_redundancy_bound hn1 (κ n)⟩

/-! ### 2. Single-Deletion Systematic Codes (`cor:single-deletion-systematic`) -/

/-- Ambient syndrome bound $\max\{1, n^2\}$ for the single-PID syndrome $\nu_n$. -/
def singleDelPIDSpaceCard (n : ℕ) : ℕ :=
  max 1 (n ^ 2)

lemma singleDelPIDSpaceCard_def (n : ℕ) : singleDelPIDSpaceCard n = max 1 (n ^ 2) := by rfl

lemma singleDelPIDSpaceCard_pos (n : ℕ) : 0 < singleDelPIDSpaceCard n := by
  rw [singleDelPIDSpaceCard_def]
  omega

/-- Indexed single-PID syndrome mapping $\mathcal{S}_n \to \mathrm{Fin}(\max\{1, n^2\})$ induced by
$\nu_n$ (`cor:single-deletion-systematic`). -/
def singleDelPIDIdx (n : ℕ) (μ : Equiv.Perm (Fin n)) : Fin (singleDelPIDSpaceCard n) :=
  if hn : 1 ≤ n then
    have : NeZero n := ⟨by omega⟩
    let p := zmodPairFin n (singlePIDSyndrome n μ)
    ⟨p.val, lt_of_lt_of_le p.isLt
      ((le_max_right 1 (n ^ 2)).trans_eq (singleDelPIDSpaceCard_def n).symm)⟩
  else ⟨0, singleDelPIDSpaceCard_pos n⟩

lemma singleDelPIDIdx_eq_iff {n : ℕ} (hn : 1 ≤ n) (μ ν : Equiv.Perm (Fin n)) :
    singleDelPIDIdx n μ = singleDelPIDIdx n ν ↔
      singlePIDSyndrome n μ = singlePIDSyndrome n ν := by
  have : NeZero n := ⟨by omega⟩
  have hval : ∀ π : Equiv.Perm (Fin n),
      (singleDelPIDIdx n π).val = (zmodPairFin n (singlePIDSyndrome n π)).val := fun π ↦ by
    dsimp only [singleDelPIDIdx]
    simp only [hn, ↓reduceDIte]
  rw [Fin.ext_iff, hval μ, hval ν]
  exact ⟨fun h ↦ zmodPairFin_injective n (Fin.ext h),
    fun h ↦ congrArg (fun x ↦ (zmodPairFin n x).val) h⟩

/-- Every fiber of `singleDelPIDIdx n` ($n \ge 1$) corrects a single PID. -/
theorem singleDelPIDIdx_fiber_isPIDCode {n : ℕ} (hn : 1 ≤ n)
    (j : Fin (singleDelPIDSpaceCard n)) :
    IsPIDCode 1 (Finset.univ.filter fun μ ↦ singleDelPIDIdx n μ = j) :=
  (isPermDelCode_pid 1 _).mp <|
    isPermDelCode_fiber_of_eq_iff .pid (singlePIDSyndrome n) (singleDelPIDIdx n)
      (singleDelPIDIdx_eq_iff hn)
      (fun a ↦ (isPermDelCode_pid 1 _).mpr (singlePIDSyndrome_fiber_isPIDCode_one n a)) j

/-- Full-systematic single-PID encoder on $\mathcal{S}_n$ with $r = 4$ redundancy markers
(`cor:single-deletion-systematic`). -/
noncomputable def singleDelPIDEnc (n : ℕ) (μ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 4)) :=
  compilerEnc n 4 1 (singleDelPIDIdx n) μ

lemma singleDelPIDEnc_def (n : ℕ) :
    singleDelPIDEnc n = compilerEnc n 4 1 (singleDelPIDIdx n) := by rfl

@[simp]
lemma singleDelPIDEnc_apply (n : ℕ) (μ : Equiv.Perm (Fin n)) :
    singleDelPIDEnc n μ = compilerEnc n 4 1 (singleDelPIDIdx n) μ := by rfl

/-- Full-systematic single-PID codebook on $\mathcal{S}_{n+4}$
(`cor:single-deletion-systematic`). -/
noncomputable def singleDelPIDCode (n : ℕ) : Finset (Equiv.Perm (Fin (n + 4))) :=
  compilerCode n 4 1 (singleDelPIDIdx n)

lemma singleDelPIDCode_def (n : ℕ) :
    singleDelPIDCode n = compilerCode n 4 1 (singleDelPIDIdx n) := by rfl

/-- Explicit single-PID systematic decoder (`cor:single-deletion-systematic`). -/
noncomputable def singleDelPIDDec (n d : ℕ) (y : Equiv.Perm (Fin (n + 4 - d))) :
    Option (Equiv.Perm (Fin n)) :=
  compilerPIDDec n 4 1 d (singleDelPIDIdx n) y

lemma singleDelPIDDec_def (n d : ℕ) (y : Equiv.Perm (Fin (n + 4 - d))) :
    singleDelPIDDec n d y = compilerPIDDec n 4 1 d (singleDelPIDIdx n) y := by rfl

/-- Elementary modulo-$n$ Varshamov–Tenengolts syndrome on permutations
$\mathrm{VT}_n(\alpha(\mu)) \in \mathbb{Z}_n$ (`cor:single-deletion-systematic`). -/
def singleDelSIDSyndrome (n : ℕ) (μ : Equiv.Perm (Fin n)) : ZMod n :=
  vtSyndromeMod n (permSignature μ)

lemma singleDelSIDSyndrome_def (n : ℕ) (μ : Equiv.Perm (Fin n)) :
    singleDelSIDSyndrome n μ = vtSyndromeMod n (permSignature μ) := by rfl

private lemma singleDelSIDSyndrome_unique_aux {k : ℕ} (m : Fin k → ℕ)
    {n : ℕ} (hm : profileLen m = n) (hm1 : ∀ a : Fin k, m a = 1)
    {u v : Fin n → Fin k} (hu : Function.Bijective u) (hv : Function.Bijective v)
    (hsyn : vtSyndromeMod n (fun i : Fin (n - 1) ↦
        if u ⟨i.val, by omega⟩ < u ⟨i.val + 1, by omega⟩ then (1 : ZMod 2) else 0) =
      vtSyndromeMod n (fun i : Fin (n - 1) ↦
        if v ⟨i.val, by omega⟩ < v ⟨i.val + 1, by omega⟩ then (1 : ZMod 2) else 0))
    {w : List (Fin k)}
    (hwu : ∃ I : Finset (Fin n), I.card = 1 ∧ delSIDList I u = w)
    (hwv : ∃ I : Finset (Fin n), I.card = 1 ∧ delSIDList I v = w) :
    u = v := by
  subst hm
  have hcnt : ∀ (f : Fin (profileLen m) → Fin k), Function.Bijective f →
      ∀ a : Fin k, symCount f a = m a := fun f hf a ↦ by
    obtain ⟨i₀, hi₀⟩ := hf.2 a
    have hset : (Finset.univ.filter fun i : Fin (profileLen m) ↦ f i = a) = {i₀} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ hf.1 (h.trans hi₀.symm), fun h ↦ h ▸ hi₀⟩
    rw [symCount_def, hset, Finset.card_singleton, hm1 a]
  let x : MultiPerm m := ⟨u, hcnt u hu⟩
  let y : MultiPerm m := ⟨v, hcnt v hv⟩
  have hsig : ∀ (f : Fin (profileLen m) → Fin k), Function.Injective f →
      mpSignature f = fun i : Fin (profileLen m - 1) ↦
        if f ⟨i.val, by omega⟩ < f ⟨i.val + 1, by omega⟩ then (1 : ZMod 2) else 0 :=
    fun f hf ↦ funext fun i ↦ by
      have hne : f ⟨i.val, by omega⟩ ≠ f ⟨i.val + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (hf h); dsimp at this; omega
      change (if f ⟨i.val, by omega⟩ ≤ f ⟨i.val + 1, by omega⟩ then (1 : ZMod 2) else 0) = _
      simp only [le_iff_lt_or_eq, hne, or_false]
  have hvt : mpVTSyndrome x.1 = mpVTSyndrome y.1 := by
    change vtSyndromeMod (profileLen m) (mpSignature u) =
      vtSyndromeMod (profileLen m) (mpSignature v)
    rwa [hsig u hu.1, hsig v hv.1]
  have hxu : w ∈ mpSIDDescendantsExact 1 x.1 := by
    obtain ⟨I, hI, hw⟩ := hwu; exact mem_mpSIDDescendantsExact_iff.mpr ⟨I, hI, hw⟩
  have hyv : w ∈ mpSIDDescendantsExact 1 y.1 := by
    obtain ⟨I, hI, hw⟩ := hwv; exact mem_mpSIDDescendantsExact_iff.mpr ⟨I, hI, hw⟩
  exact congrArg Subtype.val (mpVTSyndrome_single_sid_unique hvt hxu hyv)

/-- Every fiber of `singleDelSIDSyndrome n` corrects a single SID
(`cor:single-deletion-systematic`). -/
theorem singleDelSIDSyndrome_fiber_isSIDCode_one (n : ℕ) (a : ZMod n) :
    IsSIDCode 1 (Finset.univ.filter fun μ : Equiv.Perm (Fin n) ↦ singleDelSIDSyndrome n μ = a) := by
  cases n with
  | zero =>
    rw [isSIDCode_iff]
    intro π _ σ _ hne
    exact absurd (Subsingleton.elim π σ) hne
  | succ k =>
    rw [isSIDCode_iff]
    intro π hπ σ hσ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, singleDelSIDSyndrome_def] at hπ hσ
    rw [Finset.disjoint_left]
    intro y hyπ hyσ
    obtain ⟨w, hwπ, hwσ⟩ := (exists_common_sidDescendantLe_iff_exact (Nat.succ_pos k) π σ).mp
      ⟨y, hyπ, hyσ⟩
    have hplen : profileLen (fun _ : Fin (k + 1) ↦ 1) = k + 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have heq := singleDelSIDSyndrome_unique_aux (fun _ : Fin (k + 1) ↦ 1)
      hplen (fun _ ↦ rfl) π.bijective σ.bijective (hπ.trans hσ.symm)
      (mem_sidDescendantsExact_iff.mp hwπ) (mem_sidDescendantsExact_iff.mp hwσ)
    exact hne (Equiv.ext (congrFun heq))

/-- Ambient syndrome bound $\max\{1, n\}$ for `singleDelSIDSyndrome`. -/
def singleDelSIDSpaceCard (n : ℕ) : ℕ :=
  max 1 n

lemma singleDelSIDSpaceCard_def (n : ℕ) : singleDelSIDSpaceCard n = max 1 n := by rfl

lemma singleDelSIDSpaceCard_pos (n : ℕ) : 0 < singleDelSIDSpaceCard n := by
  rw [singleDelSIDSpaceCard_def]
  omega

/-- Indexed single-SID syndrome mapping $\mathcal{S}_n \to \mathrm{Fin}(\max\{1, n\})$ induced by
$\mathrm{VT}_n(\alpha(\mu))$ (`cor:single-deletion-systematic`). -/
def singleDelSIDIdx (n : ℕ) (μ : Equiv.Perm (Fin n)) : Fin (singleDelSIDSpaceCard n) :=
  if hn : 1 ≤ n then
    have : NeZero n := ⟨by omega⟩
    ⟨(singleDelSIDSyndrome n μ).val, lt_of_lt_of_le (ZMod.val_lt _)
      ((le_max_right 1 n).trans_eq (singleDelSIDSpaceCard_def n).symm)⟩
  else ⟨0, singleDelSIDSpaceCard_pos n⟩

lemma singleDelSIDIdx_eq_iff {n : ℕ} (hn : 1 ≤ n) (μ ν : Equiv.Perm (Fin n)) :
    singleDelSIDIdx n μ = singleDelSIDIdx n ν ↔
      singleDelSIDSyndrome n μ = singleDelSIDSyndrome n ν := by
  have : NeZero n := ⟨by omega⟩
  have hval : ∀ π : Equiv.Perm (Fin n),
      (singleDelSIDIdx n π).val = (singleDelSIDSyndrome n π).val := fun π ↦ by
    dsimp only [singleDelSIDIdx]
    simp only [hn, ↓reduceDIte]
  rw [Fin.ext_iff, hval μ, hval ν]
  exact ⟨fun h ↦ ZMod.val_injective n h, congrArg ZMod.val⟩

/-- Every fiber of `singleDelSIDIdx n` ($n \ge 1$) corrects a single SID. -/
theorem singleDelSIDIdx_fiber_isSIDCode {n : ℕ} (hn : 1 ≤ n)
    (j : Fin (singleDelSIDSpaceCard n)) :
    IsSIDCode 1 (Finset.univ.filter fun μ ↦ singleDelSIDIdx n μ = j) :=
  (isPermDelCode_sid 1 _).mp <|
    isPermDelCode_fiber_of_eq_iff .sid (singleDelSIDSyndrome n) (singleDelSIDIdx n)
      (singleDelSIDIdx_eq_iff hn)
      (fun a ↦ (isPermDelCode_sid 1 _).mpr (singleDelSIDSyndrome_fiber_isSIDCode_one n a)) j

/-- Full-systematic single-SID encoder on $\mathcal{S}_n$ with $r = 3$ redundancy markers
(`cor:single-deletion-systematic`). -/
noncomputable def singleDelSIDEnc (n : ℕ) (μ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 3)) :=
  compilerEnc n 3 1 (singleDelSIDIdx n) μ

lemma singleDelSIDEnc_def (n : ℕ) :
    singleDelSIDEnc n = compilerEnc n 3 1 (singleDelSIDIdx n) := by rfl

@[simp]
lemma singleDelSIDEnc_apply (n : ℕ) (μ : Equiv.Perm (Fin n)) :
    singleDelSIDEnc n μ = compilerEnc n 3 1 (singleDelSIDIdx n) μ := by rfl

/-- Full-systematic single-SID codebook on $\mathcal{S}_{n+3}$
(`cor:single-deletion-systematic`). -/
noncomputable def singleDelSIDCode (n : ℕ) : Finset (Equiv.Perm (Fin (n + 3))) :=
  compilerCode n 3 1 (singleDelSIDIdx n)

lemma singleDelSIDCode_def (n : ℕ) :
    singleDelSIDCode n = compilerCode n 3 1 (singleDelSIDIdx n) := by rfl

/-- Explicit single-SID systematic decoder (`cor:single-deletion-systematic`). -/
noncomputable def singleDelSIDDec (n : ℕ) (y : List (Fin (n + 3))) :
    Option (Equiv.Perm (Fin n)) :=
  compilerSIDDec n 3 1 (singleDelSIDIdx n) y

lemma singleDelSIDDec_def (n : ℕ) (y : List (Fin (n + 3))) :
    singleDelSIDDec n y = compilerSIDDec n 3 1 (singleDelSIDIdx n) y := by rfl

/-- Combined threshold for the single-PID ($r = 4$) and single-SID ($r = 3$) systematic codes. -/
def singleDelThreshold : ℕ :=
  max 1 (max (compilerThreshold 4 1 1) (compilerThreshold 3 1 1))

lemma singleDelThreshold_def :
    singleDelThreshold =
      max 1 (max (compilerThreshold 4 1 1) (compilerThreshold 3 1 1)) := by rfl

/-- Exact recovery of `singleDelPIDDec` for $n \ge \mathrm{singleDelThreshold}$ and $d \le 1$. -/
theorem singleDelPIDDec_eq_some {n d : ℕ} (hn : singleDelThreshold ≤ n) (hd : d ≤ 1)
    (μ : Equiv.Perm (Fin n)) {y : Equiv.Perm (Fin (n + 4 - d))}
    (hy : y ∈ pidDescendantsExact d (singleDelPIDEnc n μ)) :
    singleDelPIDDec n d y = some μ := by
  rw [singleDelThreshold_def] at hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hth : compilerThreshold 4 1 1 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hcap : singleDelPIDSpaceCard n ≤ (outerCodeClass n 4 1).card :=
    compiler_capacity_le_card_outerCodeClass (a := 2) (c := 1) (by decide) (by decide)
      (by rw [singleDelPIDSpaceCard_def, Nat.max_eq_right (by nlinarith)]; nlinarith) hth
  rw [singleDelPIDDec_def]
  rw [singleDelPIDEnc_apply] at hy
  exact compilerPIDDec_eq_some (by decide) hd hcap (singleDelPIDIdx n)
    (singleDelPIDIdx_fiber_isPIDCode hn1) μ hy

/-- Exact recovery of `singleDelSIDDec` for $n \ge \mathrm{singleDelThreshold}$. -/
theorem singleDelSIDDec_eq_some {n : ℕ} (hn : singleDelThreshold ≤ n)
    (μ : Equiv.Perm (Fin n)) {y : List (Fin (n + 3))}
    (hy : y ∈ sidDescendantsLe 1 (singleDelSIDEnc n μ)) :
    singleDelSIDDec n y = some μ := by
  rw [singleDelThreshold_def] at hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hth : compilerThreshold 3 1 1 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hcap : singleDelSIDSpaceCard n ≤ (outerCodeClass n 3 1).card :=
    compiler_capacity_le_card_outerCodeClass (a := 1) (c := 1) (by decide) (by decide)
      (by rw [singleDelSIDSpaceCard_def, Nat.max_eq_right hn1, pow_one, one_mul]; omega) hth
  rw [singleDelSIDDec_def]
  rw [singleDelSIDEnc_apply] at hy
  exact compilerSIDDec_eq_some (by decide) hcap (singleDelSIDIdx n)
    (singleDelSIDIdx_fiber_isSIDCode hn1) μ hy

/-- **Single-Deletion Systematic Codes** (`cor:single-deletion-systematic`):
for all sufficiently large $n$, `singleDelPIDEnc n` (using $4$ markers) and `singleDelSIDEnc n`
(using $3$ markers) are full-systematic codes correcting a single PID and a single SID with
redundancies $4 \log_2 n + O(1)$ and $3 \log_2 n + O(1)$ bits, respectively. -/
theorem single_deletion_systematic_codes :
    ∃ N₀ : ℕ, ∃ C : ℝ, ∀ n, N₀ ≤ n →
      IsFullSystematic (singleDelPIDEnc n) ∧
      IsPIDCode 1 (singleDelPIDCode n) ∧
      |codeRedundancy (n + 4) (singleDelPIDCode n) - 4 * Real.logb 2 (n : ℝ)| ≤ C ∧
      IsFullSystematic (singleDelSIDEnc n) ∧
      IsSIDCode 1 (singleDelSIDCode n) ∧
      |codeRedundancy (n + 3) (singleDelSIDCode n) - 3 * Real.logb 2 (n : ℝ)| ≤ C := by
  have hpid := systematic_outer_compiler .pid (r := 4) (t := 1) (a := 2) (c := 1) (N_in := 1)
    (by decide) (by decide) singleDelPIDIdx
    (fun n hn ↦ by rw [singleDelPIDSpaceCard_def, Nat.max_eq_right (by nlinarith)]; nlinarith)
    (fun n hn j ↦ (isPermDelCode_pid 1 _).mpr (singleDelPIDIdx_fiber_isPIDCode hn j))
  have hsid := systematic_outer_compiler .sid (r := 3) (t := 1) (a := 1) (c := 1) (N_in := 1)
    (by decide) (by decide) singleDelSIDIdx
    (fun n hn ↦ by rw [singleDelSIDSpaceCard_def, Nat.max_eq_right hn, pow_one, one_mul]; omega)
    (fun n hn j ↦ (isPermDelCode_sid 1 _).mpr (singleDelSIDIdx_fiber_isSIDCode hn j))
  refine ⟨singleDelThreshold, max (compilerRedundancyConst 4) (compilerRedundancyConst 3),
    fun n hn ↦ ?_⟩
  rw [singleDelThreshold_def] at hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hth4 : compilerThreshold 4 1 1 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hth3 : compilerThreshold 3 1 1 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  obtain ⟨_, hp1, hp2, hp3⟩ := hpid n (max_le (max_le hn1 hn1) hth4)
  obtain ⟨_, hs1, hs2, hs3⟩ := hsid n (max_le (max_le hn1 hn1) hth3)
  rw [isPermDelCode_pid] at hp2
  rw [isPermDelCode_sid] at hs2
  rw [singleDelPIDEnc_def, singleDelPIDCode_def, singleDelSIDEnc_def, singleDelSIDCode_def]
  exact ⟨hp1, hp2, by simpa using hp3.trans (le_max_left _ _),
    hs1, hs2, by simpa using hs3.trans (le_max_right _ _)⟩

end Papers.arxiv_2609_37578
