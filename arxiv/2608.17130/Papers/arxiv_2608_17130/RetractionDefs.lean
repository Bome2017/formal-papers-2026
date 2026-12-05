module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pomeranz, "Caged Retractions of
   Polymatroids", arXiv:2608.17130, https://arxiv.org/abs/2608.17130. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Minimal
public import Papers.arxiv_2608_17130.EmbeddedMinors

/-!
# Core Section 3 Retraction Operators and Theorem 3.5

This module defines the $\kappa$-projection, $\kappa$-maximal elements, the $\kappa$-retraction
$\mathrm{Ret}_\kappa(J)$, and section-defining vectors from Section 3 of Ari Pomeranz,
*Caged Retractions of Polymatroids* (`arXiv:2608.17130`), and proves idempotence, Lemma 3.20,
and Theorem 3.5 (`isMConvexSet_retract`).

## Main declarations

- `kproj`, `kprojSet`, `kmax`, `retract`, `retract_eq_kmax_kprojSet`, `retract_retract_self`,
  `retract_maxVec`, `isCaged_retract`.
- `exists_kmax_ge_kproj`, `exists_retract_ge_kproj`, `retract_nonempty`.
- `isMConvexSet_retract`, `IsSectionVector`, `sectionVectors`.

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- Section 3 definitions & `\label{theorem:retraction_is_polymatroid}`: `kproj`, `kprojSet`,
  `kmax`, `retract`, `retract_eq_kmax_kprojSet`, `retract_retract_self`, `retract_maxVec`,
  `isCaged_retract`, `isMConvexSet_retract`.
- `\label{lemma:projection_always_independent}`: `exists_kmax_ge_kproj`, `exists_retract_ge_kproj`.
- Section 3 section-defining vector definitions: `IsSectionVector`, `sectionVectors`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130

public section

open Set Function

section Retraction

/-- The $\kappa$-projection $\mathrm{proj}_\kappa(v) = v \wedge \kappa$ on $\mathbb{N}^n$. -/
def kproj {n : ℕ} (κ v : Fin n → ℕ) : Fin n → ℕ := v ⊓ κ

lemma kproj_def {n : ℕ} (κ v : Fin n → ℕ) : kproj κ v = v ⊓ κ := by rfl

@[simp] lemma kproj_apply {n : ℕ} (κ v : Fin n → ℕ) (i : Fin n) :
    kproj κ v i = min (v i) (κ i) := by rfl

lemma kproj_le_left {n : ℕ} (κ v : Fin n → ℕ) : kproj κ v ≤ v := inf_le_left

lemma kproj_le_right {n : ℕ} (κ v : Fin n → ℕ) : kproj κ v ≤ κ := inf_le_right

lemma kproj_mono {n : ℕ} (κ : Fin n → ℕ) {u v : Fin n → ℕ} (h : u ≤ v) :
    kproj κ u ≤ kproj κ v := inf_le_inf_right κ h

@[simp] lemma kproj_kproj {n : ℕ} (κ v : Fin n → ℕ) : kproj κ (kproj κ v) = kproj κ v := by
  ext i; simp

lemma kproj_eq_self_of_le {n : ℕ} {κ v : Fin n → ℕ} (h : v ≤ κ) : kproj κ v = v :=
  inf_eq_left.mpr h

/-- Image $\mathrm{proj}_\kappa(X)$ of a subset `X ⊆ Fin n → ℕ` under $\mathrm{proj}_\kappa$. -/
def kprojSet {n : ℕ} (κ : Fin n → ℕ) (X : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  kproj κ '' X

lemma kprojSet_def {n : ℕ} (κ : Fin n → ℕ) (X : Set (Fin n → ℕ)) :
    kprojSet κ X = kproj κ '' X := by rfl

@[simp] lemma mem_kprojSet_iff {n : ℕ} {κ : Fin n → ℕ} {X : Set (Fin n → ℕ)} {x : Fin n → ℕ} :
    x ∈ kprojSet κ X ↔ ∃ v ∈ X, kproj κ v = x := Iff.rfl

@[simp] lemma kprojSet_kprojSet {n : ℕ} (κ : Fin n → ℕ) (X : Set (Fin n → ℕ)) :
    kprojSet κ (kprojSet κ X) = kprojSet κ X := by
  ext x; simp only [mem_kprojSet_iff]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, (kproj_kproj κ v).symm⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨kproj κ v, ⟨v, hv, rfl⟩, kproj_kproj κ v⟩

/-- The set $X^{\max_\kappa}$ of $\kappa$-maximal elements of `X`: elements `v ∈ X` whose
$\kappa$-projection is coordinatewise maximal in $\mathrm{proj}_\kappa(X)$. -/
def kmax {n : ℕ} (κ : Fin n → ℕ) (X : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  {v ∈ X | Maximal (· ∈ kprojSet κ X) (kproj κ v)}

lemma kmax_def {n : ℕ} (κ : Fin n → ℕ) (X : Set (Fin n → ℕ)) :
    kmax κ X = {v ∈ X | Maximal (· ∈ kprojSet κ X) (kproj κ v)} := by rfl

@[simp] lemma mem_kmax_iff {n : ℕ} {κ : Fin n → ℕ} {X : Set (Fin n → ℕ)} {v : Fin n → ℕ} :
    v ∈ kmax κ X ↔ v ∈ X ∧ Maximal (· ∈ kprojSet κ X) (kproj κ v) := Iff.rfl

lemma kmax_subset {n : ℕ} (κ : Fin n → ℕ) (X : Set (Fin n → ℕ)) : kmax κ X ⊆ X :=
  fun _ hv ↦ hv.1

/-- The $\kappa$-retraction $\mathrm{Ret}_\kappa(J) = \mathrm{proj}_\kappa(J^{\max_\kappa})$. -/
def retract {n : ℕ} (κ : Fin n → ℕ) (J : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  kprojSet κ (kmax κ J)

lemma retract_def {n : ℕ} (κ : Fin n → ℕ) (J : Set (Fin n → ℕ)) :
    retract κ J = kprojSet κ (kmax κ J) := by rfl

@[simp] lemma mem_retract_iff {n : ℕ} {κ : Fin n → ℕ} {J : Set (Fin n → ℕ)} {x : Fin n → ℕ} :
    x ∈ retract κ J ↔ Maximal (· ∈ kprojSet κ J) x := by
  constructor
  · rintro ⟨v, ⟨_, hmax⟩, rfl⟩; exact hmax
  · intro hmax
    obtain ⟨v, hv, rfl⟩ := hmax.prop
    exact ⟨v, ⟨hv, hmax⟩, rfl⟩

/-- Equivalence of the two definitions of retraction:
$\mathrm{Ret}_\kappa(J) = (\mathrm{proj}_\kappa(J))^{\max_\kappa}$. -/
theorem retract_eq_kmax_kprojSet {n : ℕ} (κ : Fin n → ℕ) (J : Set (Fin n → ℕ)) :
    retract κ J = kmax κ (kprojSet κ J) := by
  ext x
  simp only [mem_retract_iff, mem_kmax_iff, kprojSet_kprojSet]
  refine ⟨fun h ↦ ⟨h.prop, ?_⟩, fun ⟨hx, hmax⟩ ↦ ?_⟩
  · obtain ⟨v, _, rfl⟩ := h.prop
    rwa [kproj_kproj]
  · obtain ⟨v, _, rfl⟩ := hx
    rwa [kproj_kproj] at hmax

/-- Retraction is idempotent:
$\mathrm{Ret}_\kappa(\mathrm{Ret}_\kappa(J)) = \mathrm{Ret}_\kappa(J)$. -/
@[simp] theorem retract_retract_self {n : ℕ} (κ : Fin n → ℕ) (J : Set (Fin n → ℕ)) :
    retract κ (retract κ J) = retract κ J := by
  ext x
  have hproj_ret : kprojSet κ (retract κ J) = retract κ J := by
    ext y
    simp only [mem_kprojSet_iff, mem_retract_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨v, _, rfl⟩ := hz.prop
      rwa [kproj_kproj]
    · intro hy
      obtain ⟨v, _, rfl⟩ := hy.prop
      exact ⟨kproj κ v, hy, kproj_kproj κ v⟩
  rw [mem_retract_iff, hproj_ret, mem_retract_iff]
  refine ⟨fun h ↦ (mem_retract_iff.mp h.prop),
    fun hx ↦ ⟨mem_retract_iff.mpr hx, fun y hy hxy ↦ hx.2 (mem_retract_iff.mp hy).prop hxy⟩⟩

/-- Retracting an M-convex set `J` to its minimal cage `maxVec J` fixes `J`. -/
theorem retract_maxVec {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) :
    retract (maxVec J) J = J := by
  have hproj : kprojSet (maxVec J) J = J := by
    ext x
    simp only [mem_kprojSet_iff]
    refine ⟨fun ⟨α, hα, hEq⟩ ↦ ?_, fun hx ↦ ⟨x, hx, kproj_eq_self_of_le (le_maxVec hJ hx)⟩⟩
    rw [kproj_eq_self_of_le (le_maxVec hJ hα)] at hEq
    exact hEq ▸ hα
  ext x
  rw [mem_retract_iff, hproj]
  refine ⟨fun h ↦ h.prop, fun hx ↦ ⟨hx, fun y hy hxy ↦ ?_⟩⟩
  by_contra hnot
  have hlt : x < y := lt_of_le_not_ge hxy hnot
  have hsize := vecSize_lt_of_lt hlt
  have heq := hJ.vecSize_eq hx hy
  omega

/-- Every element of `retract κ J` is bounded above by `κ`. -/
theorem isCaged_retract {n : ℕ} (κ : Fin n → ℕ) (J : Set (Fin n → ℕ)) :
    IsCaged κ (retract κ J) := by
  rw [isCaged_def]
  intro x hx
  obtain ⟨v, _, rfl⟩ := (mem_retract_iff.mp hx).prop
  exact kproj_le_right κ v

/-- **Lemma 3.20**: for any M-convex set `J` and $\alpha \in J$, there exists
$\beta \in J^{\max_\kappa}$ with $\mathrm{proj}_\kappa(\alpha) \le \mathrm{proj}_\kappa(\beta)$. -/
theorem exists_kmax_ge_kproj {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (κ : Fin n → ℕ) {α : Fin n → ℕ} (hα : α ∈ J) :
    ∃ β ∈ kmax κ J, kproj κ α ≤ kproj κ β := by
  have hPfin : (kprojSet κ J).Finite := hJ.finite.image (kproj κ)
  let U : Finset (Fin n → ℕ) := hPfin.toFinset.filter (kproj κ α ≤ ·)
  have hUne : U.Nonempty :=
    ⟨kproj κ α, Finset.mem_filter.mpr ⟨hPfin.mem_toFinset.mpr ⟨α, hα, rfl⟩, le_rfl⟩⟩
  obtain ⟨y, hyU, hymax⟩ := U.exists_max_image vecSize hUne
  obtain ⟨hyPfin, hle⟩ := Finset.mem_filter.mp hyU
  have hyP : y ∈ kprojSet κ J := hPfin.mem_toFinset.mp hyPfin
  obtain ⟨β, hβJ, rfl⟩ := hyP
  have hmax : Maximal (· ∈ kprojSet κ J) (kproj κ β) := by
    refine ⟨⟨β, hβJ, rfl⟩, fun z hz hyz ↦ ?_⟩
    by_contra hnot
    have hlt : kproj κ β < z := lt_of_le_not_ge hyz hnot
    have hzU : z ∈ U := Finset.mem_filter.mpr ⟨hPfin.mem_toFinset.mpr hz, hle.trans hyz⟩
    have hsz := hymax z hzU
    have hslt := vecSize_lt_of_lt hlt
    omega
  exact ⟨β, ⟨hβJ, hmax⟩, hle⟩

/-- Corollary of Lemma 3.20: for every $\alpha \in J$, there exists $x \in \mathrm{Ret}_\kappa(J)$
with $\mathrm{proj}_\kappa(\alpha) \le x$. -/
theorem exists_retract_ge_kproj {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (κ : Fin n → ℕ) {α : Fin n → ℕ} (hα : α ∈ J) :
    ∃ x ∈ retract κ J, kproj κ α ≤ x :=
  let ⟨β, hβ, hle⟩ := exists_kmax_ge_kproj hJ κ hα
  ⟨kproj κ β, ⟨β, hβ, rfl⟩, hle⟩

/-- The retraction of an M-convex set is nonempty. -/
theorem retract_nonempty {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) (κ : Fin n → ℕ) :
    (retract κ J).Nonempty :=
  let ⟨_, hα⟩ := hJ.nonempty
  let ⟨x, hx, _⟩ := exists_retract_ge_kproj hJ κ hα
  ⟨x, hx⟩

private lemma kproj_elemExch_gt {n : ℕ} {κ α : Fin n → ℕ} {i j : Fin n}
    (hij : i ≠ j) (hi : α i < κ i) (hj : κ j < α j) :
    kproj κ (elemExch α i j) = kproj κ α + Pi.single i 1 := by
  ext k
  rw [kproj_apply, elemExch_apply, Pi.add_apply, kproj_apply, Pi.single_apply]
  by_cases hki : k = i
  · subst hki; simp only [hij, ↓reduceIte]; omega
  · by_cases hkj : k = j
    · subst hkj; simp only [hij.symm, ↓reduceIte]; omega
    · simp only [hki, hkj, ↓reduceIte]; omega

private lemma kproj_elemExch_le {n : ℕ} {κ α : Fin n → ℕ} {i j : Fin n}
    (hij : i ≠ j) (hi : α i < κ i) (hj : α j ≤ κ j) :
    kproj κ (elemExch α i j) = elemExch (kproj κ α) i j := by
  ext k
  rw [kproj_apply, elemExch_apply, elemExch_apply, kproj_apply]
  by_cases hki : k = i
  · subst hki; simp only [hij, ↓reduceIte]; omega
  · by_cases hkj : k = j
    · subst hkj; simp only [hij.symm, ↓reduceIte]; omega
    · simp only [hki, hkj, ↓reduceIte]; omega

/-- **Theorem 3.5**: for any M-convex set `J` and cage `κ`, the $\kappa$-retraction `retract κ J`
is an M-convex set (and is $\kappa$-caged by `isCaged_retract`). -/
theorem isMConvexSet_retract {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) (κ : Fin n → ℕ) :
    IsMConvexSet (retract κ J) := by
  refine isMConvexSet_iff_weakExchange.mpr ⟨retract_nonempty hJ κ, (weakExchangeAxiom_def _).mpr ?_⟩
  intro x hx y hy i hxi
  have hxMax : Maximal (· ∈ kprojSet κ J) x := mem_retract_iff.mp hx
  have hyMax : Maximal (· ∈ kprojSet κ J) y := mem_retract_iff.mp hy
  obtain ⟨α, hαJ, rfl⟩ := hxMax.prop
  obtain ⟨β, hβJ, rfl⟩ := hyMax.prop
  have hαi_lt_κ : α i < κ i := by
    have h1 : kproj κ β i ≤ κ i := kproj_le_right κ β i
    have h2 : kproj κ α i = min (α i) (κ i) := rfl
    omega
  have hαi_lt_βi : α i < β i := by
    have h1 : kproj κ β i ≤ β i := kproj_le_left κ β i
    have h2 : kproj κ α i = min (α i) (κ i) := rfl
    omega
  obtain ⟨j, hjlt, hα'J, _⟩ := hJ.exchange hαJ hβJ hαi_lt_βi
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have hαj_le_κ : α j ≤ κ j := by
    by_contra! hgt
    have hproj_gt : kproj κ (elemExch α i j) = kproj κ α + Pi.single i 1 :=
      kproj_elemExch_gt hij hαi_lt_κ hgt
    have hle : kproj κ α ≤ kproj κ (elemExch α i j) := by
      rw [hproj_gt]; exact le_self_add
    have hge := hxMax.2 ⟨elemExch α i j, hα'J, rfl⟩ hle
    have hge_i := hge i
    rw [hproj_gt, Pi.add_apply, Pi.single_eq_same] at hge_i
    exact Nat.not_succ_le_self _ hge_i
  have hproj_eq : kproj κ (elemExch α i j) = elemExch (kproj κ α) i j :=
    kproj_elemExch_le hij hαi_lt_κ hαj_le_κ
  have hxj : kproj κ β j < kproj κ α j := by
    simp only [kproj_apply]; omega
  refine ⟨j, hxj, mem_retract_iff.mpr ⟨⟨elemExch α i j, hα'J, hproj_eq⟩, ?_⟩⟩
  intro w hw hle_w
  by_contra hnot_le
  obtain ⟨γ₀, hγ₀J, rfl⟩ := hw
  obtain ⟨z, hzRet, hwz⟩ := exists_retract_ge_kproj hJ κ hγ₀J
  have hz_ge : elemExch (kproj κ α) i j ≤ z := hle_w.trans hwz
  have hz_ne : elemExch (kproj κ α) i j ≠ z := fun heq ↦ hnot_le (heq ▸ hwz)
  have hzMax : Maximal (· ∈ kprojSet κ J) z := mem_retract_iff.mp hzRet
  obtain ⟨γ, hγJ, rfl⟩ := hzMax.prop
  have hzj : kproj κ γ j = kproj κ α j - 1 := by
    have hge_j := hz_ge j
    rw [elemExch_apply_right _ hij] at hge_j
    by_contra hne_j
    have hge_x : kproj κ α ≤ kproj κ γ := fun m ↦ by
      by_cases hmj : m = j
      · rw [hmj]; exact Nat.le_of_pred_lt (lt_of_le_of_ne hge_j (Ne.symm hne_j))
      · by_cases hmi : m = i
        · have hm := hz_ge m
          rw [hmi, elemExch_apply_left _ hij] at hm
          rw [hmi]; exact Nat.le_of_succ_le hm
        · have hm := hz_ge m
          rw [elemExch_apply_of_ne _ hmi hmj] at hm
          exact hm
    have hle_x := hxMax.2 ⟨γ, hγJ, rfl⟩ hge_x
    have hle_i := hle_x i
    have hge_i := hz_ge i
    rw [elemExch_apply_left _ hij] at hge_i
    exact Nat.not_succ_le_self _ (hge_i.trans hle_i)
  have hαj_ge1 : 1 ≤ α j := by omega
  have hproj_αj : kproj κ α j = α j := by rw [kproj_apply, min_eq_left hαj_le_κ]
  have hγj_lt_κ : γ j < κ j := by
    have h1 : kproj κ γ j ≤ γ j := kproj_le_left κ γ j
    have h2 : kproj κ γ j = min (γ j) (κ j) := rfl
    omega
  have hγj_lt_αj : γ j < α j := by
    have h1 : kproj κ γ j = min (γ j) (κ j) := rfl
    omega
  obtain ⟨k, hklt, hγ'J, _⟩ := hJ.exchange hγJ hαJ hγj_lt_αj
  have hjk : j ≠ k := fun h ↦ by subst h; omega
  have hγk_le_κ : γ k ≤ κ k := by
    by_contra! hgt
    have hproj_gt : kproj κ (elemExch γ j k) = kproj κ γ + Pi.single j 1 :=
      kproj_elemExch_gt hjk hγj_lt_κ hgt
    have hle_z : kproj κ γ ≤ kproj κ (elemExch γ j k) := by
      rw [hproj_gt]; exact le_self_add
    have hge_z := hzMax.2 ⟨elemExch γ j k, hγ'J, rfl⟩ hle_z
    have hge_zj := hge_z j
    rw [hproj_gt, Pi.add_apply, Pi.single_eq_same] at hge_zj
    exact Nat.not_succ_le_self _ hge_zj
  have hproj_γ' : kproj κ (elemExch γ j k) = elemExch (kproj κ γ) j k :=
    kproj_elemExch_le hjk hγj_lt_κ hγk_le_κ
  have hproj_γk : kproj κ γ k = γ k := by rw [kproj_apply, min_eq_left hγk_le_κ]
  have hαk_lt_γk : kproj κ α k < kproj κ γ k := by
    have h1 : kproj κ α k ≤ α k := kproj_le_left κ α k
    omega
  have hdom : kproj κ α ≤ elemExch (kproj κ γ) j k := fun m ↦ by
    have hzm := hz_ge m
    by_cases hmj : m = j
    · rw [hmj, elemExch_apply_left _ hjk, hzj]; exact Nat.le_succ_of_pred_le le_rfl
    · by_cases hmk : m = k
      · rw [hmk, elemExch_apply_right _ hjk]; exact Nat.le_sub_one_of_lt hαk_lt_γk
      · rw [elemExch_apply_of_ne _ hmj hmk]
        by_cases hmi : m = i
        · subst hmi; rw [elemExch_apply_left _ hij] at hzm
          exact Nat.le_of_succ_le hzm
        · rw [elemExch_apply_of_ne _ hmi hmj] at hzm; exact hzm
  have hsize_z : vecSize (kproj κ α) < vecSize (kproj κ γ) := by
    have h1 := vecSize_lt_of_lt (lt_of_le_of_ne hz_ge hz_ne)
    have hproj_αj_pos : 1 ≤ kproj κ α j := by omega
    rw [vecSize_elemExch hproj_αj_pos] at h1
    exact h1
  have hsize_γ' : vecSize (elemExch (kproj κ γ) j k) = vecSize (kproj κ γ) := by
    have hγk_pos : 1 ≤ kproj κ γ k := by omega
    exact vecSize_elemExch hγk_pos
  have hge_x := hxMax.2 ⟨elemExch γ j k, hγ'J, hproj_γ'⟩ hdom
  have hsz_le := vecSize_mono hge_x
  omega

/-- A vector $\tau \in \mathbb{N}^n$ is a *section-defining vector* for
$\mathrm{proj}_\kappa \colon J^{\max_\kappa} \to \mathrm{Ret}_\kappa(J)$ if
$\tau = \alpha - \mathrm{proj}_\kappa(\alpha)$ for some $\alpha \in J^{\max_\kappa}$. -/
def IsSectionVector {n : ℕ} (κ : Fin n → ℕ) (J : Set (Fin n → ℕ)) (τ : Fin n → ℕ) : Prop :=
  ∃ α ∈ kmax κ J, τ = α - kproj κ α

lemma isSectionVector_def {n : ℕ} (κ : Fin n → ℕ) (J : Set (Fin n → ℕ)) (τ : Fin n → ℕ) :
    IsSectionVector κ J τ ↔ ∃ α ∈ kmax κ J, τ = α - kproj κ α := Iff.rfl

/-- The set $S = \{\alpha - \mathrm{proj}_\kappa(\alpha) \mid \alpha \in J^{\max_\kappa}\}$ of
all section-defining vectors. -/
def sectionVectors {n : ℕ} (κ : Fin n → ℕ) (J : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  {τ | IsSectionVector κ J τ}

lemma sectionVectors_def {n : ℕ} (κ : Fin n → ℕ) (J : Set (Fin n → ℕ)) :
    sectionVectors κ J = {τ | IsSectionVector κ J τ} := by rfl

@[simp] lemma mem_sectionVectors_iff {n : ℕ} {κ : Fin n → ℕ} {J : Set (Fin n → ℕ)}
    {τ : Fin n → ℕ} :
    τ ∈ sectionVectors κ J ↔ IsSectionVector κ J τ := Iff.rfl

end Retraction

end

end Papers.arxiv_2608_17130
