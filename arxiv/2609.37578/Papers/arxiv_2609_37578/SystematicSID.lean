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
public import Papers.arxiv_2609_37578.OuterChannel
public import Papers.arxiv_2609_37578.OuterCode
public import Papers.arxiv_2609_37578.InnerSID
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full-Systematic $t$-SID Correcting Code

Formalizes Sections 4.2 and 4.3 (Algebraic Outer Partition and The Full-Systematic SID
Construction) of *Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions*
(`arXiv:2609.37578v1`).

## Main declarations

- `sidDeletedMarkers`, `sidDeletedData`, `sidOuterProject`, `sidOuterProject_mem_projectedOuterSet`,
  `eq_of_common_gapWord_sid`: recovery of deleted markers $E$ and deleted data count $\delta$ from
  a stable SID outer word, projection $\Lambda_{\delta,E}(w) \in \mathcal{T}_{\le t}(z)$, and
  outer-syndrome uniqueness (`lem:sid-to-outer-projection`).
- `permToStableOuter`, `permToStableOuter_delSIDList_interleavePerm`,
  `sidOuterProject_permToStableOuter_mem`, `extractDataSID`,
  `extractDataSID_delSIDList_interleavePerm`, `extractDataSID_mem_sidDescendantsLe`: bridges from
  permutation SID outputs to the projected outer channel and surviving data subsequence $y|_{[n]}$.
- `sidMarkers`, `sidOuterClass`, `systematicSIDThreshold`,
  `innerSIDSpaceCard_le_card_sidOuterClass`: marker count $r = 4t$, outer class
  $\mathcal{A}_{n,t}^{\mathrm{SID}} = \mathcal{A}_{n,4t,t}$, threshold $n_{\mathrm{SID}}(t)$
  (`eq:selected-sid-outer-size`, `eq:sid-n0`), and
  $M_{n,t}^{\mathrm{SID}} \le |\mathcal{A}_{n,t}^{\mathrm{SID}}|$.
- `sidSyndromeIdx`, `sidSyndromeOfIdx`, `sidSyndromeIdx_lt`, `sidSyndromeOfIdx_sidSyndromeIdx`,
  `sidSyndromeIdx_injective`: base-$p$ syndrome indexing and Euclidean inversion (`eq:sid-index`).
- `systematicSIDOuterVec`, `systematicSIDEnc`, `systematicSIDOuterVec_mem`,
  `rankOuterVec_systematicSIDOuterVec`, `isFullSystematic_systematicSIDEnc`,
  `systematicSIDEnc_injective`: full-systematic SID encoder (`con:systematic-sid-encoder`).
- `systematicSIDDec`, `systematicSIDDec_eq_some`: explicit SID decoder and unique recovery
  (`con:systematic-sid-decoder`).
- `systematicSIDCode`, `systematicSIDCode_isSIDCode`, `systematicSIDCode_redundancy`,
  `main_systematic_sid`: full-systematic $t$-SID code and $4t \log_2 n + O_t(1)$ redundancy
  (`thm:systematic-sid`).

## Source correspondence

- `main_paper/sid.tex` (`lem:sid-to-outer-projection`, `eq:selected-sid-outer-size`, `eq:sid-n0`,
  `eq:sid-index`, `con:systematic-sid-encoder`, `con:systematic-sid-decoder`,
  `thm:systematic-sid`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37578

/-! ### 1. SID-to-Projected-PID Reduction (`lem:sid-to-outer-projection`) -/

/-- Set of deleted marker labels $E \subseteq [r]$ determined solely from a stable word `w`. -/
def sidDeletedMarkers (r : ℕ) (w : List OuterSym) : Finset (Fin r) :=
  Finset.univ.filter fun j ↦ some j.val ∉ w

lemma sidDeletedMarkers_def (r : ℕ) (w : List OuterSym) :
    sidDeletedMarkers r w = Finset.univ.filter fun j ↦ some j.val ∉ w := by rfl

@[simp]
lemma mem_sidDeletedMarkers_iff {r : ℕ} {w : List OuterSym} {j : Fin r} :
    j ∈ sidDeletedMarkers r w ↔ some j.val ∉ w := by
  rw [sidDeletedMarkers_def]
  simp

/-- Number of deleted data placeholders $\delta = d - |E|$ determined solely from a stable outer
word `w` descended from a word of length $n + r$. -/
def sidDeletedData (n r : ℕ) (w : List OuterSym) : ℕ :=
  (n + r - w.length) - (sidDeletedMarkers r w).card

lemma sidDeletedData_def (n r : ℕ) (w : List OuterSym) :
    sidDeletedData n r w = (n + r - w.length) - (sidDeletedMarkers r w).card := by rfl

/-- Deterministic SID-to-projected-PID outer map $\Lambda_{\delta,E}(w)$ computed directly from a
stable outer word `w` (`lem:sid-to-outer-projection`). -/
def sidOuterProject (n r : ℕ) (w : List OuterSym) : List OuterSym :=
  maskAndRelabel (sidDeletedData n r w) (sidDeletedMarkers r w) w

lemma sidOuterProject_def (n r : ℕ) (w : List OuterSym) :
    sidOuterProject n r w =
      maskAndRelabel (sidDeletedData n r w) (sidDeletedMarkers r w) w := by rfl

/-- On any SID descendant of $W_n(z)$, `sidDeletedMarkers` recovers `deletedMarkers z I`. -/
theorem sidDeletedMarkers_delSIDList {n r : ℕ} (z : Fin r → Fin (n + 1))
    (I : Finset (Fin (n + r))) :
    sidDeletedMarkers r (delSIDList I (gapWordFn z)) = deletedMarkers z I := by
  ext j
  rw [mem_sidDeletedMarkers_iff, mem_deletedMarkers_iff, delSIDList_eq_filter]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    gapWordFn_eq_some_iff, exists_eq_right, not_not]

/-- On any SID descendant of $W_n(z)$, `sidDeletedData` recovers $|I| - |E|$. -/
theorem sidDeletedData_delSIDList {n r : ℕ} (z : Fin r → Fin (n + 1))
    (I : Finset (Fin (n + r))) :
    sidDeletedData n r (delSIDList I (gapWordFn z)) = I.card - (deletedMarkers z I).card := by
  have hle : I.card ≤ n + r := (Finset.card_le_univ I).trans_eq (Fintype.card_fin (n + r))
  rw [sidDeletedData_def, length_delSIDList, sidDeletedMarkers_delSIDList,
    Nat.sub_sub_self hle]

/-- Applying `sidOuterProject` to an SID descendant of $W_n(z)$ yields `projectedOuterWord z I`. -/
theorem sidOuterProject_delSIDList {n r : ℕ} (z : Fin r → Fin (n + 1))
    (I : Finset (Fin (n + r))) :
    sidOuterProject n r (delSIDList I (gapWordFn z)) = projectedOuterWord z I := by
  rw [sidOuterProject_def, sidDeletedData_delSIDList, sidDeletedMarkers_delSIDList,
    projectedOuterWord_def]

/-- **SID-to-Projected-PID Reduction (Part 1)** (`lem:sid-to-outer-projection`):
for any deletion set $I$ with $|I| \le t$, $\Lambda_{\delta,E}(w) \in \mathcal{T}_{\le t}(z)$. -/
theorem sidOuterProject_mem_projectedOuterSet {n r t : ℕ} (z : Fin r → Fin (n + 1))
    {I : Finset (Fin (n + r))} (hI : I.card ≤ t) :
    sidOuterProject n r (delSIDList I (gapWordFn z)) ∈ projectedOuterSet n r t z := by
  rw [sidOuterProject_delSIDList]
  exact mem_projectedOuterSet_iff.mpr ⟨I, hI, rfl⟩

/-- **SID-to-Projected-PID Reduction (Part 2)** (`lem:sid-to-outer-projection`):
for $r \ge 2t$, if $z$ and $z'$ share the same outer syndrome $\Omega_{n,r,t}$ and $W_n(z)$,
$W_n(z')$ share an SID descendant after at most $t$ deletions, then $z = z'$. -/
theorem eq_of_common_gapWord_sid {n r t : ℕ} (hr : 2 * t ≤ r)
    {z z' : Fin r → Fin (n + 1)} (hs : outerSyndrome n r t z = outerSyndrome n r t z')
    {I I' : Finset (Fin (n + r))} (hI : I.card ≤ t) (hI' : I'.card ≤ t)
    (hw : delSIDList I (gapWordFn z) = delSIDList I' (gapWordFn z')) : z = z' := by
  by_contra hne
  have hdisj := outerSyndrome_fiber_disjoint hr hne hs
  have h1 := sidOuterProject_mem_projectedOuterSet z hI
  have h2 := sidOuterProject_mem_projectedOuterSet z' hI'
  rw [hw] at h1
  exact Finset.disjoint_left.mp hdisj h1 h2

/-! ### 2. Permutation-to-Outer Bridge and SID Data Extraction -/

/-- Convert a permutation SID output over `Fin (n + r)` to a stable outer word by replacing data
symbols `< n` with `none` ($D$) and marker symbols `n + j` with `some j`. -/
def permToStableOuter (n r : ℕ) (y : List (Fin (n + r))) : List OuterSym :=
  y.map fun a ↦ if a.val < n then none else some (a.val - n)

lemma permToStableOuter_def (n r : ℕ) (y : List (Fin (n + r))) :
    permToStableOuter n r y =
      y.map fun a ↦ if a.val < n then none else some (a.val - n) := by rfl

/-- Converting an SID descendant of $\mathrm{Int}_z(\mu)$ to a stable outer word produces the
corresponding SID descendant of $W_n(z)$, independently of $\mu$. -/
theorem permToStableOuter_delSIDList_interleavePerm {n r : ℕ} (z : Fin r → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (I : Finset (Fin (n + r))) :
    permToStableOuter n r (delSIDList I (interleavePerm z μ)) = delSIDList I (gapWordFn z) := by
  rw [permToStableOuter_def, delSIDList_eq_filter, delSIDList_eq_filter, List.map_map]
  refine List.map_congr_left fun p _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [interleavePerm_apply]
  cases hw : gapWordFn z p with
  | none =>
    rw [interleaveFun_of_none z μ hw]
    simp
  | some m =>
    rw [interleaveFun_of_some z μ hw]
    simp

/-- Every up-to-$t$ SID descendant $y$ of $\mathrm{Int}_z(\mu)$ maps under `permToStableOuter` and
`sidOuterProject` into $\mathcal{T}_{\le t}(z)$. -/
theorem sidOuterProject_permToStableOuter_mem {n r t : ℕ} (z : Fin r → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) {y : List (Fin (n + r))}
    (hy : y ∈ sidDescendantsLe t (interleavePerm z μ)) :
    sidOuterProject n r (permToStableOuter n r y) ∈ projectedOuterSet n r t z := by
  obtain ⟨I, hI, rfl⟩ := mem_sidDescendantsLe_iff.mp hy
  rw [permToStableOuter_delSIDList_interleavePerm]
  exact sidOuterProject_mem_projectedOuterSet z hI

/-- Extract the surviving data subsequence $y|_{[n]}$ from a list over `Fin (n + r)`. -/
def extractDataSID (n r : ℕ) (y : List (Fin (n + r))) : List (Fin n) :=
  y.filterMap fun a ↦ if h : a.val < n then some ⟨a.val, h⟩ else none

lemma extractDataSID_def (n r : ℕ) (y : List (Fin (n + r))) :
    extractDataSID n r y =
      y.filterMap fun a ↦ if h : a.val < n then some ⟨a.val, h⟩ else none := by rfl

private lemma extractDataSID_filter_lt (n r : ℕ) (y : List (Fin (n + r))) :
    extractDataSID n r (y.filter fun a ↦ decide (a.val < n)) = extractDataSID n r y := by
  rw [extractDataSID_def, extractDataSID_def]
  induction y with
  | nil => rfl
  | cons a l ih => by_cases h : a.val < n <;> simp [h, ih]

private lemma length_extractDataSID (n r : ℕ) (y : List (Fin (n + r))) :
    (extractDataSID n r y).length = (y.filter fun a ↦ decide (a.val < n)).length := by
  rw [extractDataSID_def]
  induction y with
  | nil => rfl
  | cons a l ih => by_cases h : a.val < n <;> simp [h, ih]

private lemma extractDataSID_ofFn_interleavePerm {n r : ℕ} (z : Fin r → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) :
    extractDataSID n r (List.ofFn (interleavePerm z μ)) = List.ofFn μ := by
  rw [← extractDataSID_filter_lt, ← filterSeq_def, filterSeq_interleavePerm, extractDataSID_def,
    List.filterMap_map]
  have hcomp :
      ((fun a : Fin (n + r) ↦ if h : a.val < n then some ⟨a.val, h⟩ else none) ∘
        Fin.castAdd r) = some := by
    funext x; simp
  rw [hcomp, List.filterMap_some]

/-- Extracting data symbols from an SID descendant of $\mathrm{Int}_z(\mu)$ (deleting $I$, of which
$\delta = |I| - |E|$ are data positions) yields an exact-$\delta$ SID descendant of $\mu$. -/
theorem extractDataSID_delSIDList_interleavePerm {n r : ℕ} (z : Fin r → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (I : Finset (Fin (n + r))) :
    extractDataSID n r (delSIDList I (interleavePerm z μ)) ∈
      sidDescendantsExact (I.card - (deletedMarkers z I).card) μ := by
  obtain ⟨hsurv, hδn⟩ := card_survivingData_eq z I
  rw [mem_sidDescendantsExact_iff_sublist hδn]
  refine ⟨?_, ?_⟩
  · have hfm : List.Sublist (extractDataSID n r (delSIDList I (interleavePerm z μ)))
        (extractDataSID n r (List.ofFn (interleavePerm z μ))) := by
      rw [extractDataSID_def, extractDataSID_def]
      exact (delSIDList_sublist I (interleavePerm z μ)).filterMap _
    rwa [extractDataSID_ofFn_interleavePerm] at hfm
  · rw [length_extractDataSID, delSIDList_eq_filter, List.filter_map, List.length_map,
      List.filter_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange (n + r)).filter _)]
    rw [show ((List.finRange (n + r)).filter _).toFinset =
        Iᶜ.filter fun p ↦ gapWordFn z p = none by
      ext p
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, Function.comp_apply, decide_eq_true_eq, interleavePerm_lt_iff,
        Finset.mem_filter, Finset.mem_compl, and_comm], hsurv]

/-- Extracting data symbols from any up-to-$t$ SID descendant of $\mathrm{Int}_z(\mu)$ yields an
up-to-$t$ SID descendant of $\mu$. -/
theorem extractDataSID_mem_sidDescendantsLe {n r t : ℕ} (z : Fin r → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) {y : List (Fin (n + r))}
    (hy : y ∈ sidDescendantsLe t (interleavePerm z μ)) :
    extractDataSID n r y ∈ sidDescendantsLe t μ := by
  obtain ⟨I, hI, rfl⟩ := mem_sidDescendantsLe_iff.mp hy
  obtain ⟨J, hJ, hJeq⟩ :=
    mem_sidDescendantsExact_iff.mp (extractDataSID_delSIDList_interleavePerm z μ I)
  exact mem_sidDescendantsLe_iff.mpr ⟨J, by omega, hJeq⟩

/-! ### 3. Parameters and Threshold (`eq:selected-sid-outer-size`, `eq:sid-n0`) -/

/-- Number of redundancy markers $r = 4t$ for the full-systematic $t$-SID construction. -/
def sidMarkers (t : ℕ) : ℕ := 4 * t

lemma sidMarkers_def (t : ℕ) : sidMarkers t = 4 * t := by rfl

/-- Outer syndrome class $\mathcal{A}_{n,t}^{\mathrm{SID}} = \mathcal{A}_{n,4t,t}$ for the
systematic SID code (`eq:selected-sid-outer-size`). -/
noncomputable def sidOuterClass (n t : ℕ) : Finset (Fin (4 * t) → Fin (n + 1)) :=
  outerCodeClass n (4 * t) t

lemma sidOuterClass_def (n t : ℕ) :
    sidOuterClass n t = outerCodeClass n (4 * t) t := by rfl

/-- Threshold $n_{\mathrm{SID}}(t) = \max\{3t, 2^{3t-1} B_{4t,t} Q_{4t,t} - 1\}$ ensuring
$|\mathcal{A}_{n,t}^{\mathrm{SID}}| \ge M_{n,t}^{\mathrm{SID}}$ (`eq:sid-n0`). -/
def systematicSIDThreshold (t : ℕ) : ℕ :=
  max (3 * t) (2 ^ (3 * t - 1) * outerColorCount (4 * t) t * outerMomentConst (4 * t) t - 1)

lemma systematicSIDThreshold_def (t : ℕ) :
    systematicSIDThreshold t =
      max (3 * t)
        (2 ^ (3 * t - 1) * outerColorCount (4 * t) t * outerMomentConst (4 * t) t - 1) := by
  rfl

private lemma three_mul_le_of_threshold {n t : ℕ} (hn : systematicSIDThreshold t ≤ n) :
    3 * t ≤ n := by
  rw [systematicSIDThreshold_def] at hn
  exact le_trans (le_max_left _ _) hn

/-- Cardinality inequality $M_{n,t}^{\mathrm{SID}} \le |\mathcal{A}_{n,t}^{\mathrm{SID}}|$ for
$t \ge 1$ and $n \ge n_{\mathrm{SID}}(t)$ (`eq:selected-sid-outer-size`, `eq:sid-n0`). -/
theorem innerSIDSpaceCard_le_card_sidOuterClass {n t : ℕ} (ht : 1 ≤ t)
    (hn : systematicSIDThreshold t ≤ n) :
    innerSIDSpaceCard n t ≤ (sidOuterClass n t).card := by
  rw [systematicSIDThreshold_def] at hn
  have h3t : 3 * t ≤ n := le_trans (le_max_left _ _) hn
  have hC : 2 ^ (3 * t - 1) * outerColorCount (4 * t) t * outerMomentConst (4 * t) t - 1 ≤ n :=
    le_trans (le_max_right _ _) hn
  have hBQ_pos : 0 < outerColorCount (4 * t) t * outerMomentConst (4 * t) t :=
    Nat.mul_pos (outerColorCount_pos _ _) (outerMomentConst_pos _ _)
  have hprod_pos :
      0 < 2 ^ (3 * t - 1) * outerColorCount (4 * t) t * outerMomentConst (4 * t) t := by
    have hpow : 0 < 2 ^ (3 * t - 1) := pow_pos (by decide) _
    rw [mul_assoc]
    exact Nat.mul_pos hpow hBQ_pos
  have hC_succ :
      2 ^ (3 * t - 1) * outerColorCount (4 * t) t * outerMomentConst (4 * t) t ≤ n + 1 := by
    omega
  have hM : innerSIDSpaceCard n t ≤ 2 ^ (3 * t - 1) * (n + 1) ^ (3 * t - 1) :=
    (innerSIDSpaceCard_lt ht (by omega)).le
  have hA := card_outerCodeClass_ge_nat (n := n) (r := 4 * t) (t := t) (by omega)
  have hexp : 4 * t - t = (3 * t - 1) + 1 := by omega
  rw [sidOuterClass_def]
  refine Nat.le_of_mul_le_mul_left ?_ hBQ_pos
  calc
    outerColorCount (4 * t) t * outerMomentConst (4 * t) t * innerSIDSpaceCard n t
        ≤ outerColorCount (4 * t) t * outerMomentConst (4 * t) t *
            (2 ^ (3 * t - 1) * (n + 1) ^ (3 * t - 1)) := Nat.mul_le_mul_left _ hM
    _ = (2 ^ (3 * t - 1) * outerColorCount (4 * t) t * outerMomentConst (4 * t) t) *
            (n + 1) ^ (3 * t - 1) := by ring
    _ ≤ (n + 1) * (n + 1) ^ (3 * t - 1) := Nat.mul_le_mul_right _ hC_succ
    _ = (n + 1) ^ ((3 * t - 1) + 1) := by rw [pow_succ']
    _ = (n + 1) ^ (4 * t - t) := by rw [hexp]
    _ ≤ outerColorCount (4 * t) t * outerMomentConst (4 * t) t *
            (outerCodeClass n (4 * t) t).card := hA

/-! ### 4. Base-$p$ Syndrome Indexing (`eq:sid-index`) -/

/-- Base-$p$ integer index $\mathrm{idx}_p(a) = \sum_{k=0}^{3t-2} \tilde{a}_k p^k$ of an inner
SID syndrome (`eq:sid-index`). -/
def sidSyndromeIdx (n t : ℕ) (a : Fin (3 * t - 1) → ZMod (sidPrime n)) : ℕ :=
  ∑ k : Fin (3 * t - 1), (a k).val * (sidPrime n) ^ k.val

lemma sidSyndromeIdx_def (n t : ℕ) (a : Fin (3 * t - 1) → ZMod (sidPrime n)) :
    sidSyndromeIdx n t a = ∑ k : Fin (3 * t - 1), (a k).val * (sidPrime n) ^ k.val := by rfl

/-- Explicit base-$p$ Euclidean inversion recovering $a \in \mathbb{F}_p^{3t-1}$ from its integer
index (`eq:sid-index`). -/
def sidSyndromeOfIdx (n t q : ℕ) : Fin (3 * t - 1) → ZMod (sidPrime n) :=
  fun k ↦ (((q / (sidPrime n) ^ k.val) % sidPrime n : ℕ) : ZMod (sidPrime n))

lemma sidSyndromeOfIdx_def (n t q : ℕ) :
    sidSyndromeOfIdx n t q =
      fun k ↦ (((q / (sidPrime n) ^ k.val) % sidPrime n : ℕ) : ZMod (sidPrime n)) := by rfl

@[simp]
lemma sidSyndromeOfIdx_apply (n t q : ℕ) (k : Fin (3 * t - 1)) :
    sidSyndromeOfIdx n t q k =
      (((q / (sidPrime n) ^ k.val) % sidPrime n : ℕ) : ZMod (sidPrime n)) := by rfl

private lemma base_sum_lt {p : ℕ} (hp : 0 < p) :
    ∀ (m : ℕ) (d : Fin m → ℕ), (∀ k, d k < p) → (∑ k : Fin m, d k * p ^ k.val) < p ^ m
  | 0, _, _ => by simp
  | m + 1, d, hd => by
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hpre : (∑ k : Fin m, d k.castSucc * p ^ k.val) < p ^ m :=
      base_sum_lt hp m (fun k ↦ d k.castSucc) (fun k ↦ hd k.castSucc)
    have hlast : d (Fin.last m) + 1 ≤ p := hd (Fin.last m)
    have hmul : (d (Fin.last m) + 1) * p ^ m ≤ p * p ^ m := Nat.mul_le_mul_right _ hlast
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith

private lemma base_sum_div_mod {p : ℕ} (hp : 0 < p) :
    ∀ (m : ℕ) (d : Fin m → ℕ), (∀ k, d k < p) →
      ∀ j : Fin m, ((∑ k : Fin m, d k * p ^ k.val) / p ^ j.val) % p = d j
  | 0, _, _, j => j.elim0
  | m + 1, d, hd, j => by
    have hsplit :
        ∑ k : Fin (m + 1), d k * p ^ k.val =
          d 0 + p * ∑ k : Fin m, d k.succ * p ^ k.val := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.val_succ, pow_succ']
      ring
    rw [hsplit]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hd 0)
    · intro j'
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (hd 0), zero_add]
      exact base_sum_div_mod hp m (fun k ↦ d k.succ) (fun k ↦ hd k.succ) j'

/-- Every base-$p$ inner syndrome index lies strictly below $M_{n,t}^{\mathrm{SID}} = p^{3t-1}$
(`eq:sid-index`). -/
theorem sidSyndromeIdx_lt (n t : ℕ) (a : Fin (3 * t - 1) → ZMod (sidPrime n)) :
    sidSyndromeIdx n t a < innerSIDSpaceCard n t := by
  rw [sidSyndromeIdx_def, innerSIDSpaceCard_def]
  exact base_sum_lt (sidPrime_prime n).pos (3 * t - 1) (fun k ↦ (a k).val)
    (fun k ↦ ZMod.val_lt (a k))

/-- Left-inverse identity: `sidSyndromeOfIdx` exactly inverts `sidSyndromeIdx` (`eq:sid-index`). -/
@[simp]
theorem sidSyndromeOfIdx_sidSyndromeIdx (n t : ℕ) (a : Fin (3 * t - 1) → ZMod (sidPrime n)) :
    sidSyndromeOfIdx n t (sidSyndromeIdx n t a) = a := by
  funext k
  rw [sidSyndromeOfIdx_apply, sidSyndromeIdx_def,
    base_sum_div_mod (sidPrime_prime n).pos (3 * t - 1) (fun i ↦ (a i).val)
      (fun i ↦ ZMod.val_lt (a i)) k,
    ZMod.natCast_zmod_val]

/-- Injectivity of the base-$p$ inner SID syndrome index (`eq:sid-index`). -/
theorem sidSyndromeIdx_injective (n t : ℕ) : Function.Injective (sidSyndromeIdx n t) :=
  fun a b h ↦ by
    have h' := congrArg (sidSyndromeOfIdx n t) h
    rwa [sidSyndromeOfIdx_sidSyndromeIdx, sidSyndromeOfIdx_sidSyndromeIdx] at h'

/-! ### 5. Full-Systematic SID Encoder (`con:systematic-sid-encoder`) -/

/-- Outer marker vector $z_{\mathrm{SID}}^{(q)} \in \mathcal{A}_{n,t}^{\mathrm{SID}}$ unranked
from $q = \mathrm{idx}_p(\kappa_{n,t}^{\mathrm{SID}}(\mu))$ (`con:systematic-sid-encoder`). -/
noncomputable def systematicSIDOuterVec (n t : ℕ) (μ : Equiv.Perm (Fin n)) :
    Fin (4 * t) → Fin (n + 1) :=
  let q := sidSyndromeIdx n t (innerSIDSyndrome n t μ)
  if hq : q < (sidOuterClass n t).card then
    unrankOuterVec (sidOuterClass n t) q hq
  else
    fun _ ↦ 0

lemma systematicSIDOuterVec_def (n t : ℕ) (μ : Equiv.Perm (Fin n)) :
    systematicSIDOuterVec n t μ =
      if hq : sidSyndromeIdx n t (innerSIDSyndrome n t μ) < (sidOuterClass n t).card then
        unrankOuterVec (sidOuterClass n t) (sidSyndromeIdx n t (innerSIDSyndrome n t μ)) hq
      else
        fun _ ↦ 0 := by
  rfl

/-- Full-systematic $t$-SID encoder $\mathrm{Enc}_{n,t}^{\mathrm{SID}}(\mu) =
\mathrm{Int}_{z(\mu)}(\mu) \in \mathcal{S}_{n + 4t}$ (`con:systematic-sid-encoder`). -/
noncomputable def systematicSIDEnc (n t : ℕ) (μ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 4 * t)) :=
  interleavePerm (systematicSIDOuterVec n t μ) μ

lemma systematicSIDEnc_def (n t : ℕ) (μ : Equiv.Perm (Fin n)) :
    systematicSIDEnc n t μ = interleavePerm (systematicSIDOuterVec n t μ) μ := by rfl

private lemma sidSyndromeIdx_lt_card_sidOuterClass {n t : ℕ} (ht : 1 ≤ t)
    (hn : systematicSIDThreshold t ≤ n) (μ : Equiv.Perm (Fin n)) :
    sidSyndromeIdx n t (innerSIDSyndrome n t μ) < (sidOuterClass n t).card :=
  lt_of_lt_of_le (sidSyndromeIdx_lt n t (innerSIDSyndrome n t μ))
    (innerSIDSpaceCard_le_card_sidOuterClass ht hn)

/-- For $t \ge 1$ and $n \ge n_{\mathrm{SID}}(t)$, `systematicSIDOuterVec n t μ` lies in
$\mathcal{A}_{n,t}^{\mathrm{SID}}$. -/
theorem systematicSIDOuterVec_mem {n t : ℕ} (ht : 1 ≤ t) (hn : systematicSIDThreshold t ≤ n)
    (μ : Equiv.Perm (Fin n)) : systematicSIDOuterVec n t μ ∈ sidOuterClass n t := by
  rw [systematicSIDOuterVec_def, dite_eq_left (sidSyndromeIdx_lt_card_sidOuterClass ht hn μ)]
  exact unrankOuterVec_mem _ _ _

/-- Lexicographic rank of `systematicSIDOuterVec n t μ` in $\mathcal{A}_{n,t}^{\mathrm{SID}}$
equals the base-$p$ inner syndrome index. -/
theorem rankOuterVec_systematicSIDOuterVec {n t : ℕ} (ht : 1 ≤ t)
    (hn : systematicSIDThreshold t ≤ n) (μ : Equiv.Perm (Fin n)) :
    rankOuterVec (sidOuterClass n t) (systematicSIDOuterVec n t μ) =
      sidSyndromeIdx n t (innerSIDSyndrome n t μ) := by
  rw [systematicSIDOuterVec_def, dite_eq_left (sidSyndromeIdx_lt_card_sidOuterClass ht hn μ)]
  exact rankOuterVec_unrankOuterVec _ _ _

/-- `systematicSIDEnc n t` is a full-systematic encoder (`con:systematic-sid-encoder`). -/
theorem isFullSystematic_systematicSIDEnc (n t : ℕ) :
    IsFullSystematic (systematicSIDEnc n t) := by
  have hfun : systematicSIDEnc n t = fun μ ↦ interleavePerm (systematicSIDOuterVec n t μ) μ :=
    funext fun μ ↦ systematicSIDEnc_def n t μ
  rw [hfun]
  exact isFullSystematic_interleavePerm (systematicSIDOuterVec n t)

/-- `systematicSIDEnc n t` is injective on $\mathcal{S}_n$. -/
theorem systematicSIDEnc_injective (n t : ℕ) :
    Function.Injective (systematicSIDEnc n t) :=
  (isFullSystematic_systematicSIDEnc n t).1

/-! ### 6. Full-Systematic SID Decoder (`con:systematic-sid-decoder`) -/

/-- Explicit systematic $t$-SID decoder (`con:systematic-sid-decoder`): maps the received sequence
`y` to the projected outer channel via `permToStableOuter` and `sidOuterProject`, retrieves `z`
from the outer dictionary, checks $q < M_{n,t}^{\mathrm{SID}}$ and inverts the base-$p$ index to
recover the inner syndrome `a`, and applies `innerSIDDecode` to the extracted data subsequence
$y|_{[n]}$. -/
noncomputable def systematicSIDDec (n t : ℕ) (y : List (Fin (n + 4 * t))) :
    Option (Equiv.Perm (Fin n)) :=
  match outerDictLookup t (sidOuterClass n t)
      (sidOuterProject n (4 * t) (permToStableOuter n (4 * t) y)) with
  | none => none
  | some z =>
    let q := rankOuterVec (sidOuterClass n t) z
    if q < innerSIDSpaceCard n t then
      innerSIDDecode n t (extractDataSID n (4 * t) y) (sidSyndromeOfIdx n t q)
    else none

lemma systematicSIDDec_def (n t : ℕ) (y : List (Fin (n + 4 * t))) :
    systematicSIDDec n t y =
      match outerDictLookup t (sidOuterClass n t)
          (sidOuterProject n (4 * t) (permToStableOuter n (4 * t) y)) with
      | none => none
      | some z =>
        let q := rankOuterVec (sidOuterClass n t) z
        if q < innerSIDSpaceCard n t then
          innerSIDDecode n t (extractDataSID n (4 * t) y) (sidSyndromeOfIdx n t q)
        else none := by
  rfl

/-- **Exact Recovery of `systematicSIDDec`** (`con:systematic-sid-decoder`): for $t \ge 1$,
$n \ge n_{\mathrm{SID}}(t)$, and any up-to-$t$ SID descendant $y$ of
$\mathrm{Enc}_{n,t}^{\mathrm{SID}}(\mu)$, the decoder uniquely recovers `some μ`. -/
theorem systematicSIDDec_eq_some {n t : ℕ} (ht : 1 ≤ t) (hn : systematicSIDThreshold t ≤ n)
    (μ : Equiv.Perm (Fin n)) {y : List (Fin (n + 4 * t))}
    (hy : y ∈ sidDescendantsLe t (systematicSIDEnc n t μ)) :
    systematicSIDDec n t y = some μ := by
  have h3t : 3 * t ≤ n := three_mul_le_of_threshold hn
  set z := systematicSIDOuterVec n t μ
  have hy_int : y ∈ sidDescendantsLe t (interleavePerm z μ) := by
    rwa [systematicSIDEnc_def] at hy
  have hz_mem : z ∈ sidOuterClass n t := systematicSIDOuterVec_mem ht hn μ
  have hlookup : outerDictLookup t (sidOuterClass n t)
      (sidOuterProject n (4 * t) (permToStableOuter n (4 * t) y)) = some z := by
    rw [sidOuterClass_def] at hz_mem ⊢
    exact outerDictLookup_outerCodeClass_eq_some (by omega) hz_mem
      (sidOuterProject_permToStableOuter_mem z μ hy_int)
  have hrank :
      rankOuterVec (sidOuterClass n t) z = sidSyndromeIdx n t (innerSIDSyndrome n t μ) :=
    rankOuterVec_systematicSIDOuterVec ht hn μ
  have hq_lt : rankOuterVec (sidOuterClass n t) z < innerSIDSpaceCard n t := by
    rw [hrank]; exact sidSyndromeIdx_lt n t _
  have ha : sidSyndromeOfIdx n t (rankOuterVec (sidOuterClass n t) z) =
      innerSIDSyndrome n t μ := by
    rw [hrank]; exact sidSyndromeOfIdx_sidSyndromeIdx n t _
  rw [systematicSIDDec_def, hlookup]
  dsimp only
  rw [ite_eq_left hq_lt, ha]
  exact innerSIDDecode_eq_some_of_mem_le ht h3t μ (extractDataSID_mem_sidDescendantsLe z μ hy_int)

/-! ### 7. Main Theorem: Full-Systematic $t$-SID Correcting Code (`thm:systematic-sid`) -/

/-- Codebook $\mathcal{C}_{n,t}^{\mathrm{SID}} = \mathrm{im}(\mathrm{Enc}_{n,t}^{\mathrm{SID}})
\subseteq \mathcal{S}_{n + 4t}$ (`thm:systematic-sid`). -/
noncomputable def systematicSIDCode (n t : ℕ) : Finset (Equiv.Perm (Fin (n + 4 * t))) :=
  Finset.univ.image (systematicSIDEnc n t)

lemma systematicSIDCode_def (n t : ℕ) :
    systematicSIDCode n t = Finset.univ.image (systematicSIDEnc n t) := by rfl

/-- Exact message uniqueness from a shared up-to-$t$ SID descendant (`thm:systematic-sid`). -/
theorem systematicSIDEnc_eq_of_common_descendant {n t : ℕ} (ht : 1 ≤ t)
    (hn : systematicSIDThreshold t ≤ n) {μ ν : Equiv.Perm (Fin n)}
    {y : List (Fin (n + 4 * t))}
    (hμ : y ∈ sidDescendantsLe t (systematicSIDEnc n t μ))
    (hν : y ∈ sidDescendantsLe t (systematicSIDEnc n t ν)) : μ = ν := by
  have h3t : 3 * t ≤ n := three_mul_le_of_threshold hn
  rw [systematicSIDEnc_def] at hμ hν
  have hzμ : systematicSIDOuterVec n t μ ∈ sidOuterClass n t := systematicSIDOuterVec_mem ht hn μ
  have hzν : systematicSIDOuterVec n t ν ∈ sidOuterClass n t := systematicSIDOuterVec_mem ht hn ν
  have hwμ := sidOuterProject_permToStableOuter_mem (systematicSIDOuterVec n t μ) μ hμ
  have hwν := sidOuterProject_permToStableOuter_mem (systematicSIDOuterVec n t ν) ν hν
  have hz : systematicSIDOuterVec n t μ = systematicSIDOuterVec n t ν := by
    by_contra hne
    rw [sidOuterClass_def] at hzμ hzν
    exact Finset.disjoint_left.mp (outerCodeClass_disjoint (by omega) hzμ hzν hne) hwμ hwν
  have hidx : sidSyndromeIdx n t (innerSIDSyndrome n t μ) =
      sidSyndromeIdx n t (innerSIDSyndrome n t ν) := by
    rw [← rankOuterVec_systematicSIDOuterVec ht hn μ,
      ← rankOuterVec_systematicSIDOuterVec ht hn ν, hz]
  have hsyn : innerSIDSyndrome n t μ = innerSIDSyndrome n t ν :=
    sidSyndromeIdx_injective n t hidx
  have hxμ : extractDataSID n (4 * t) y ∈ sidDescendantsLe t μ :=
    extractDataSID_mem_sidDescendantsLe _ μ hμ
  have hxν : extractDataSID n (4 * t) y ∈ sidDescendantsLe t ν :=
    extractDataSID_mem_sidDescendantsLe _ ν hν
  by_contra hne
  have hcode := innerSIDSyndrome_fiber_isSIDCode ht h3t (innerSIDSyndrome n t μ)
  have hdisj := (isSIDCode_iff.mp hcode) μ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    ν (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsyn.symm⟩) hne
  exact Finset.disjoint_left.mp hdisj hxμ hxν

/-- **Error Correction of `systematicSIDCode`** (`thm:systematic-sid`): for $t \ge 1$ and
$n \ge n_{\mathrm{SID}}(t)$, the codebook $\mathcal{C}_{n,t}^{\mathrm{SID}}$ corrects up to $t$
SIDs. -/
theorem systematicSIDCode_isSIDCode {n t : ℕ} (ht : 1 ≤ t) (hn : systematicSIDThreshold t ≤ n) :
    IsSIDCode t (systematicSIDCode n t) := by
  rw [isSIDCode_iff]
  intro π hπ σ hσ hne
  rw [systematicSIDCode_def] at hπ hσ
  obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp hπ
  obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp hσ
  rw [Finset.disjoint_left]
  intro y hyμ hyν
  exact hne (congrArg (systematicSIDEnc n t)
    (systematicSIDEnc_eq_of_common_descendant ht hn hyμ hyν))

/-- **Asymptotic Redundancy Bound** (`thm:systematic-sid`): for every $t \ge 1$,
$\mathrm{red}(\mathcal{C}_{n,t}^{\mathrm{SID}}) = 4t \log_2 n + O_t(1)$ for all
$n \ge n_{\mathrm{SID}}(t)$. -/
theorem systematicSIDCode_redundancy {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℝ, ∀ n, systematicSIDThreshold t ≤ n →
      |codeRedundancy (n + 4 * t) (systematicSIDCode n t) -
        ((4 * t : ℕ) : ℝ) * Real.logb 2 (n : ℝ)| ≤ C := by
  refine ⟨∑ j ∈ Finset.range (4 * t), Real.logb 2 ((j + 2 : ℕ) : ℝ), fun n hn ↦ ?_⟩
  have h3t : 3 * t ≤ n := three_mul_le_of_threshold hn
  rw [systematicSIDCode_def,
    codeRedundancy_image_eq_encoderRedundancy (systematicSIDEnc_injective n t)]
  obtain ⟨hlo, hhi⟩ := encoderRedundancy_bounds (n := n) (r := 4 * t) (by omega)
  have hC_nonneg : 0 ≤ ∑ j ∈ Finset.range (4 * t), Real.logb 2 ((j + 2 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun j _ ↦
      Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ j + 2 by omega))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Full-Systematic $t$-SID Correcting Code** (`thm:systematic-sid`): for every $t \ge 1$,
there exists a constant $C$ depending only on $t$ such that for all $n \ge n_{\mathrm{SID}}(t)$:
1. `systematicSIDEnc n t` is full-systematic;
2. `systematicSIDCode n t` corrects up to $t$ SIDs;
3. `systematicSIDDec n t` uniquely recovers every message $\mu \in \mathcal{S}_n$ after any
   up-to-$t$ SIDs;
4. $|\mathrm{red}(\mathcal{C}_{n,t}^{\mathrm{SID}}) - 4t \log_2 n| \le C$. -/
theorem main_systematic_sid {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℝ, ∀ n, systematicSIDThreshold t ≤ n →
      IsFullSystematic (systematicSIDEnc n t) ∧
      IsSIDCode t (systematicSIDCode n t) ∧
      (∀ (μ : Equiv.Perm (Fin n)) (y : List (Fin (n + 4 * t))),
        y ∈ sidDescendantsLe t (systematicSIDEnc n t μ) →
          systematicSIDDec n t y = some μ) ∧
      |codeRedundancy (n + 4 * t) (systematicSIDCode n t) -
        ((4 * t : ℕ) : ℝ) * Real.logb 2 (n : ℝ)| ≤ C := by
  obtain ⟨C, hC⟩ := systematicSIDCode_redundancy ht
  exact ⟨C, fun n hn ↦
    ⟨isFullSystematic_systematicSIDEnc n t,
      systematicSIDCode_isSIDCode ht hn,
      fun μ _ hy ↦ systematicSIDDec_eq_some ht hn μ hy,
      hC n hn⟩⟩

end Papers.arxiv_2609_37578
