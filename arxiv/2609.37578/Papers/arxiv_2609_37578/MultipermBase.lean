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

public import PaperLib.Combinatorics.Words.Standardization
public import Papers.arxiv_2609_37578.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FinCases

/-!
# Multipermutation Deletion Models, Stable Lift, and Parent Enumeration

Formalizes Section 5.1 of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- Fixed-composition space $\mathcal{M}(\boldsymbol m)$: `profileLen`, `symCount`, `MultiPerm`,
  `blockStart`, `blockEnd`, `blockOf`, `card_multiPerm`, `card_multiPerm_eq`,
  `card_multiPerm_le_factorial` (`mp:eq:fixed-composition-cardinality`).
- Tie-preserving standardization and deletion models: `mstd`, `mstd_def`, `mstd_lt_iff`,
  `mstd_eq_iff`, `mstd_le_iff`, `mstd_eq_of_lt_iff`, `mstd_subseq_mstd`, `MPDelModel`,
  `MPDelOutput`, `mpDelSID`, `mpDelPID`, `mpSIDDescendantsExact`, `mpSIDDescendantsLe`,
  `mpPIDDescendantsExact`, `mpPIDDescendantsLe`, `mpDescendantsExact`, `mpDescendantsLe`,
  `IsMPSIDCode`, `IsMPPIDCode`, `IsMPCode`, `mp_exists_common_sidDescendantLe_iff_exact`,
  `mp_exists_common_pidDescendantLe_iff_exact` (`mp:lem:mstd-transitivity`).
- Stable lift and block-increasing subspace: `stableLift`, `stableLift_lt_iff`,
  `stableLift_val_eq`, `BlockIncreasingSpace`, `blockOf_stableLift`,
  `stableLift_mem_blockIncreasing`, `eq_stableLift_of_lt_iff`, `stableLiftEquiv`,
  `stableLift_injective_on_multiPerm`, `stableLift_mstd_subseq`, `stableLift_delPID_mem`,
  `example_stableLift_multiperm` (`mp:lem:stable-lift`).
- Profile ambiguity and parent bounds: `profileWeight`, `vanishSets`, `profileAmbiguity`,
  `maxVanishCard`, `hasSingletonClass`, `profileAmbiguity_le`, `card_mpSID_parents_le`,
  `card_mpPID_parents_le` (`eq:B-upper`, `mp:lem:parent-enumeration`).

## Source correspondence

- `main_paper/multipermutation.tex` (`mp:eq:fixed-composition-cardinality`,
  `mp:lem:mstd-transitivity`, `mp:eq:stable-lift`, Example, `mp:lem:stable-lift`,
  `eq:B-upper`, `mp:lem:parent-enumeration`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37578

/-! ### 0. Shared Order-Embedding and Cover Helpers -/

lemma mpOrderEmbOfFin_cast {α : Type*} [LinearOrder α] {a b : ℕ} (S : Finset α)
    (ha : S.card = a) (hb : S.card = b) (i : Fin a) (j : Fin b) (hij : i.val = j.val) :
    S.orderEmbOfFin ha i = S.orderEmbOfFin hb j := by
  subst ha hb; exact congrArg (S.orderEmbOfFin rfl) (Fin.ext hij)

lemma mpOrderEmbOfFin_symm_apply {α : Type*} [LinearOrder α] {n : ℕ} (S : Finset α)
    (h : S.card = n) (x : S) : S.orderEmbOfFin h ((S.orderIsoOfFin h).symm x) = x.1 :=
  congrArg Subtype.val ((S.orderIsoOfFin h).apply_symm_apply x)

lemma mpCard_le_mul_of_cover {α β : Type*} [DecidableEq α] {S : Finset α}
    {T : Finset β} {f : β → Finset α} {c : ℕ}
    (hsub : S ⊆ T.biUnion f) (hcard : ∀ b ∈ T, (f b).card ≤ c) : S.card ≤ T.card * c :=
  (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum hcard).trans_eq (by rw [Finset.sum_const, smul_eq_mul])

lemma mpChoose_le_pow_self (a b : ℕ) : a.choose b ≤ a ^ b := calc
  a.choose b ≤ b.factorial * a.choose b := Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)
  _ = a.descFactorial b := (Nat.descFactorial_eq_factorial_mul_choose a b).symm
  _ ≤ a ^ b := Nat.descFactorial_le_pow a b

lemma mpCard_subtype_card_eq (n s : ℕ) :
    Fintype.card { S : Finset (Fin n) // S.card = s } = n.choose s := by
  rw [show Fintype.card { S : Finset (Fin n) // S.card = s } =
      (Finset.powersetCard s (Finset.univ : Finset (Fin n))).card from by
    rw [← Fintype.card_coe]; exact Fintype.card_congr ⟨fun ⟨S, hS⟩ ↦
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩,
      fun ⟨S, hS⟩ ↦ ⟨S, (Finset.mem_powersetCard.mp hS).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### 1. Fixed-Composition Multipermutations and Block Structure (§5.1) -/

/-- Total length $n = \sum_{a=1}^k m_a$ of a composition profile $\boldsymbol m$. -/
abbrev profileLen {k : ℕ} (m : Fin k → ℕ) : ℕ := ∑ a : Fin k, m a

/-- Multiplicity $N_a(u) = |\{i \in [s] : u_i = a\}|$ of symbol `a` in `u`. -/
def symCount {k s : ℕ} (u : Fin s → Fin k) (a : Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin s ↦ u i = a).card

lemma symCount_def {k s : ℕ} (u : Fin s → Fin k) (a : Fin k) :
    symCount u a = (Finset.univ.filter fun i : Fin s ↦ u i = a).card := rfl

lemma sum_symCount {k s : ℕ} (u : Fin s → Fin k) : ∑ a : Fin k, symCount u a = s := by
  simpa [symCount] using Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin s))) (t := (Finset.univ : Finset (Fin k))) (g := u)

/-- Fixed-composition multipermutation space $\mathcal{M}(\boldsymbol m)$ of words of length
$n = \sum_a m_a$ over `Fin k` having multiplicity $m_a$ for every symbol $a$. -/
abbrev MultiPerm {k : ℕ} (m : Fin k → ℕ) : Type :=
  { x : Fin (profileLen m) → Fin k // ∀ a : Fin k, symCount x a = m a }

/-- Cumulative block start $M_{a-1} = \sum_{b < a} m_b$ for symbol class `a`. -/
def blockStart {k : ℕ} (m : Fin k → ℕ) (a : Fin k) : ℕ := ∑ b ∈ Finset.univ.filter (· < a), m b

lemma blockStart_def {k : ℕ} (m : Fin k → ℕ) (a : Fin k) :
    blockStart m a = ∑ b ∈ Finset.univ.filter (· < a), m b := rfl

/-- Cumulative block end $M_a = \sum_{b \le a} m_b = M_{a-1} + m_a$ for symbol class `a`. -/
def blockEnd {k : ℕ} (m : Fin k → ℕ) (a : Fin k) : ℕ := blockStart m a + m a

lemma blockEnd_def {k : ℕ} (m : Fin k → ℕ) (a : Fin k) :
    blockEnd m a = blockStart m a + m a := rfl

private lemma blockEnd_eq_sum_le {k : ℕ} (m : Fin k → ℕ) (a : Fin k) :
    blockEnd m a = ∑ b ∈ Finset.univ.filter (· ≤ a), m b := by
  have hset : (Finset.univ.filter (· ≤ a) : Finset (Fin k)) =
      insert a (Finset.univ.filter (· < a)) := by
    ext b; simp [le_iff_lt_or_eq, or_comm]
  rw [blockEnd, blockStart, hset, Finset.sum_insert (by simp), add_comm]

private lemma blockEnd_le_blockStart_of_lt {k : ℕ} (m : Fin k → ℕ) {a b : Fin k} (hab : a < b) :
    blockEnd m a ≤ blockStart m b := by
  rw [blockEnd_eq_sum_le, blockStart]
  exact Finset.sum_le_sum_of_subset fun c hc ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ c, lt_of_le_of_lt (Finset.mem_filter.mp hc).2 hab⟩

/-- Canonical non-decreasing multipermutation sending each rank `r : Fin (profileLen m)` to the
unique symbol class `a` whose block $[M_{a-1}, M_a)$ contains `r`. -/
def blockOf {k : ℕ} (m : Fin k → ℕ) (r : Fin (profileLen m)) : Fin k :=
  (Finset.univ.filter fun a : Fin k ↦ blockStart m a ≤ r.val).max' <| by
    have hk : 0 < k := by
      by_contra hk0; have hk' : k = 0 := by omega
      subst hk'; have hr := r.isLt; simp [profileLen] at hr
    refine ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hempty : (Finset.univ.filter fun b : Fin k ↦ b < ⟨0, hk⟩) = ∅ := by
      ext b; simp [Fin.lt_def]
    simp [blockStart, hempty]

private lemma blockOf_spec {k : ℕ} (m : Fin k → ℕ) (r : Fin (profileLen m)) :
    blockStart m (blockOf m r) ≤ r.val ∧ r.val < blockEnd m (blockOf m r) := by
  let S := Finset.univ.filter fun a : Fin k ↦ blockStart m a ≤ r.val
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S _)).2, ?_⟩
  by_cases hlt : (blockOf m r).val + 1 < k
  · let a' : Fin k := ⟨(blockOf m r).val + 1, hlt⟩
    have hgt : r.val < blockStart m a' := by
      by_contra hle
      have ha' : a' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a', Nat.le_of_not_lt hle⟩
      have hmax : a' ≤ blockOf m r := Finset.le_max' S a' ha'
      have : a'.val ≤ (blockOf m r).val := hmax
      dsimp [a'] at this; omega
    have hsucc : blockStart m a' = blockEnd m (blockOf m r) := by
      rw [blockEnd_eq_sum_le, blockStart]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, a']
      omega
    rwa [hsucc] at hgt
  · have hall : (Finset.univ.filter fun b : Fin k ↦ b ≤ blockOf m r) = Finset.univ := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      have := b.isLt; omega
    rw [blockEnd_eq_sum_le, hall]; exact r.isLt

lemma blockOf_eq_iff {k : ℕ} (m : Fin k → ℕ) (r : Fin (profileLen m)) (a : Fin k) :
    blockOf m r = a ↔ blockStart m a ≤ r.val ∧ r.val < blockEnd m a := by
  refine ⟨fun h ↦ h ▸ blockOf_spec m r, fun ⟨h1, h2⟩ ↦ ?_⟩
  have ⟨g1, g2⟩ := blockOf_spec m r
  rcases lt_trichotomy (blockOf m r) a with hlt | heq | hgt
  · have := blockEnd_le_blockStart_of_lt m hlt; omega
  · exact heq
  · have := blockEnd_le_blockStart_of_lt m hgt; omega

lemma symCount_blockOf {k : ℕ} (m : Fin k → ℕ) (a : Fin k) :
    symCount (blockOf m) a = m a := by
  have hle : blockEnd m a ≤ profileLen m := by
    rw [blockEnd_eq_sum_le]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [symCount, ← Fintype.card_fin (m a), ← Finset.card_univ]; symm
  refine Finset.card_bij
    (fun (j : Fin (m a)) _ ↦ ⟨blockStart m a + j.val,
      lt_of_lt_of_le (by have := j.isLt; unfold blockEnd; omega) hle⟩)
    (fun j _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (blockOf_eq_iff m _ a).mpr
        ⟨by dsimp; omega, by have := j.isLt; unfold blockEnd; dsimp; omega⟩⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun r hr ↦ by
      have ⟨h1, h2⟩ := (blockOf_eq_iff m r a).mp (Finset.mem_filter.mp hr).2
      exact ⟨⟨r.val - blockStart m a, by unfold blockEnd at h2; omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp; omega)⟩)

lemma symCount_comp_perm {k s : ℕ} (u : Fin s → Fin k) (π : Equiv.Perm (Fin s))
    (a : Fin k) : symCount (u ∘ π) a = symCount u a :=
  Finset.card_bij (fun i _ ↦ π i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ π.injective h) (fun j hj ↦ ⟨π.symm j, by simpa using hj, by simp⟩)

/-- **Fixed-Composition Cardinality** (`mp:eq:fixed-composition-cardinality`):
$|\mathcal{M}(\boldsymbol m)| \cdot \prod_{a=1}^k m_a! = n!$. -/
theorem card_multiPerm {k : ℕ} (m : Fin k → ℕ) :
    Fintype.card (MultiPerm m) * ∏ a : Fin k, (m a).factorial = (profileLen m).factorial := by
  classical
  let f : Equiv.Perm (Fin (profileLen m)) → MultiPerm m := fun π ↦
    ⟨blockOf m ∘ π, fun a ↦ (symCount_comp_perm (blockOf m) π a).trans (symCount_blockOf m a)⟩
  have hfiber : ∀ x : MultiPerm m,
      (Finset.univ.filter fun π : Equiv.Perm (Fin (profileLen m)) ↦ f π = x).card =
        ∏ a : Fin k, (m a).factorial := fun x ↦ by
    let Sx : Fin k → Type := fun a ↦ { i : Fin (profileLen m) // x.1 i = a }
    let Sb : Fin k → Type := fun a ↦ { r : Fin (profileLen m) // blockOf m r = a }
    have hcardE : Fintype.card (∀ a : Fin k, Sx a ≃ Sb a) = ∏ a : Fin k, (m a).factorial := by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have h1 : Fintype.card (Sx a) = m a := by
        simpa [Sx, symCount, Fintype.card_subtype] using x.2 a
      have h2 : Fintype.card (Sb a) = m a := by
        simpa [Sb, symCount, Fintype.card_subtype] using symCount_blockOf m a
      rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq h1)
        (Fintype.equivFinOfCardEq h2)), Fintype.card_perm, Fintype.card_fin]
    rw [← hcardE, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨π, hπ⟩ a ↦
          have hfx : ∀ i, blockOf m (π i) = x.1 i :=
            congrFun (congrArg Subtype.val (Finset.mem_filter.mp hπ).2)
          { toFun := fun ⟨i, hi⟩ ↦ ⟨π i, (hfx i).trans hi⟩
            invFun := fun ⟨r, hr⟩ ↦ ⟨π.symm r, by rw [← hfx (π.symm r), π.apply_symm_apply, hr]⟩
            left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (π.symm_apply_apply i)
            right_inv := fun ⟨r, _⟩ ↦ Subtype.ext (π.apply_symm_apply r) }
        invFun := fun e ↦
          ⟨{ toFun := fun i ↦ (e (x.1 i) ⟨i, rfl⟩).1
             invFun := fun r ↦ ((e (blockOf m r)).symm ⟨r, rfl⟩).1
             left_inv := fun i ↦ by
               have hblk : blockOf m (e (x.1 i) ⟨i, rfl⟩).1 = x.1 i := (e (x.1 i) ⟨i, rfl⟩).2
               have hc : ∀ (a : Fin k) (ha : a = x.1 i),
                   ((e a).symm ⟨(e (x.1 i) ⟨i, rfl⟩).1, ha.symm ▸ hblk⟩).1 = i := by
                 rintro _ rfl; exact congrArg Subtype.val ((e (x.1 i)).symm_apply_apply ⟨i, rfl⟩)
               exact hc _ hblk
             right_inv := fun r ↦ by
               have hx : x.1 ((e (blockOf m r)).symm ⟨r, rfl⟩).1 = blockOf m r :=
                 ((e (blockOf m r)).symm ⟨r, rfl⟩).2
               have hc : ∀ (a : Fin k) (ha : a = blockOf m r),
                   (e a ⟨((e (blockOf m r)).symm ⟨r, rfl⟩).1, ha.symm ▸ hx⟩).1 = r := by
                 rintro _ rfl
                 exact congrArg Subtype.val ((e (blockOf m r)).apply_symm_apply ⟨r, rfl⟩)
               exact hc _ hx },
           Finset.mem_filter.mpr ⟨Finset.mem_univ _,
             Subtype.ext (funext fun i ↦ (e (x.1 i) ⟨i, rfl⟩).2)⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
        right_inv := fun _ ↦ funext fun _ ↦ Equiv.ext fun ⟨_, hi⟩ ↦ by subst hi; rfl }
  have hsum := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Equiv.Perm (Fin (profileLen m)))))
    (t := (Finset.univ : Finset (MultiPerm m))) (g := f)
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at hsum
  rw [← hsum, Finset.sum_congr rfl fun x _ ↦ hfiber x, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

/-- Exact quotient form $|\mathcal{M}(\boldsymbol m)| = n! / \prod_a m_a!$
(`mp:eq:fixed-composition-cardinality`). -/
theorem card_multiPerm_eq {k : ℕ} (m : Fin k → ℕ) :
    Fintype.card (MultiPerm m) = (profileLen m).factorial / ∏ a : Fin k, (m a).factorial := by
  rw [← card_multiPerm m, Nat.mul_div_cancel _ (Finset.prod_pos fun a _ ↦ Nat.factorial_pos (m a))]

/-- Upper bound $|\mathcal{M}(\boldsymbol m)| \le n!$. -/
theorem card_multiPerm_le_factorial {k : ℕ} (m : Fin k → ℕ) :
    Fintype.card (MultiPerm m) ≤ (profileLen m).factorial := by
  rw [← card_multiPerm m]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun a _ ↦ Nat.factorial_pos (m a))

/-! ### 2. Tie-Preserving Standardization and Multipermutation Deletion Models (§5.1) -/

/-- Tie-preserving standardization $\mathrm{mstd}(u)$ (0-indexed):
$\mathrm{mstd}(u)_i = |\{a \in \mathrm{supp}(u) : a < u_i\}|$. -/
def mstd {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α) : Fin s → ℕ :=
  fun i ↦ ((Finset.univ.image u).filter fun a ↦ a < u i).card

lemma mstd_def {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α) :
    mstd u = fun i ↦ ((Finset.univ.image u).filter fun a ↦ a < u i).card := rfl

lemma mstd_apply {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α) (i : Fin s) :
    mstd u i = ((Finset.univ.image u).filter fun a ↦ a < u i).card := rfl

/-- Strict order preservation of `mstd`:
$\mathrm{mstd}(u)_i < \mathrm{mstd}(u)_j \iff u_i < u_j$. -/
theorem mstd_lt_iff {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α) (i j : Fin s) :
    mstd u i < mstd u j ↔ u i < u j := by
  have hfwd : ∀ a b : Fin s, u a < u b → mstd u a < mstd u b := fun a b hab ↦
    Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
      ⟨fun c hc ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hc).1, lt_trans (Finset.mem_filter.mp hc).2 hab⟩,
       fun heq ↦ by
        have hmem : u a ∈ (Finset.univ.image u).filter fun c ↦ c < u b :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ a), hab⟩
        rw [← heq] at hmem
        exact lt_irrefl (u a) (Finset.mem_filter.mp hmem).2⟩
  refine ⟨fun hlt ↦ ?_, hfwd i j⟩
  rcases lt_trichotomy (u i) (u j) with h | h | h
  · exact h
  · simp [mstd, h] at hlt
  · exact absurd (hfwd j i h) (lt_asymm hlt)

/-- Tie preservation of `mstd`: $\mathrm{mstd}(u)_i = \mathrm{mstd}(u)_j \iff u_i = u_j$. -/
theorem mstd_eq_iff {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α) (i j : Fin s) :
    mstd u i = mstd u j ↔ u i = u j := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by simp [mstd, h]⟩
  rcases lt_trichotomy (u i) (u j) with h | h | h
  · exact absurd ((mstd_lt_iff u i j).mpr h) (by omega)
  · exact h
  · exact absurd ((mstd_lt_iff u j i).mpr h) (by omega)

/-- Non-strict order preservation of `mstd`. -/
theorem mstd_le_iff {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α) (i j : Fin s) :
    mstd u i ≤ mstd u j ↔ u i ≤ u j := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, mstd_lt_iff, mstd_eq_iff]

/-- Two words inducing the same total preorder have identical tie-preserving standardizations. -/
theorem mstd_eq_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β] {s : ℕ}
    {u : Fin s → α} {v : Fin s → β} (h : ∀ i j : Fin s, u i < u j ↔ v i < v j) :
    mstd u = mstd v := by
  classical
  have heq_iff : ∀ i j : Fin s, u i = u j ↔ v i = v j := fun i j ↦
    ⟨fun hui ↦ by
        rcases lt_trichotomy (v i) (v j) with hv | hv | hv
        · exact absurd ((h i j).mpr hv) (hui ▸ lt_irrefl _)
        · exact hv
        · exact absurd ((h j i).mpr hv) (hui ▸ lt_irrefl _),
      fun hvi ↦ by
        rcases lt_trichotomy (u i) (u j) with hu | hu | hu
        · exact absurd ((h i j).mp hu) (hvi ▸ lt_irrefl _)
        · exact hu
        · exact absurd ((h j i).mp hu) (hvi ▸ lt_irrefl _)⟩
  funext i
  refine Finset.card_bij
    (fun a ha ↦ v (Finset.mem_image.mp (Finset.mem_filter.mp ha).1).choose)
    (fun a ha ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem v (Finset.mem_univ _),
       (h _ i).mp ((Finset.mem_image.mp (Finset.mem_filter.mp ha).1).choose_spec.2.symm ▸
         (Finset.mem_filter.mp ha).2)⟩)
    (fun _ ha₁ _ ha₂ hv ↦
      (Finset.mem_image.mp (Finset.mem_filter.mp ha₁).1).choose_spec.2.symm.trans
        (((heq_iff _ _).mpr hv).trans
          (Finset.mem_image.mp (Finset.mem_filter.mp ha₂).1).choose_spec.2))
    (fun b hb ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
      have ha : u j ∈ (Finset.univ.image u).filter fun a ↦ a < u i := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem u (Finset.mem_univ j), (h j i).mpr (Finset.mem_filter.mp hb).2⟩
      exact ⟨u j, ha, (heq_iff _ _).mp
        (Finset.mem_image.mp (Finset.mem_filter.mp ha).1).choose_spec.2⟩)

lemma mstd_comp_equiv {α : Type*} [LinearOrder α] {a b : ℕ} (e : Fin a ≃ Fin b)
    (u : Fin b → α) (i : Fin a) : mstd (u ∘ e) i = mstd u (e i) := by
  have himg : Finset.univ.image (u ∘ e) = Finset.univ.image u := by
    ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩
  simp only [mstd, himg, Function.comp_apply]

/-- **Transitivity of Tie-Preserving Standardization** (`mp:lem:mstd-transitivity`):
$\mathrm{mstd}(\mathrm{mstd}(u)_J) = \mathrm{mstd}(u_J)$. -/
theorem mstd_subseq_mstd {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α)
    (J : Finset (Fin s)) : mstd (subseq (mstd u) J) = mstd (subseq u J) :=
  mstd_eq_of_lt_iff fun i j ↦ mstd_lt_iff u (J.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j)

/-- Multipermutation deletion model: symbol-invariant (`sid`) or permutation-invariant (`pid`). -/
inductive MPDelModel : Type
  | sid
  | pid
  deriving DecidableEq

/-- Output list type for a multipermutation deletion model over alphabet `Fin k`. -/
abbrev MPDelOutput (k : ℕ) : MPDelModel → Type
  | .sid => List (Fin k)
  | .pid => List ℕ

instance instDecidableEqMPDelOutput (k : ℕ) :
    (model : MPDelModel) → DecidableEq (MPDelOutput k model)
  | .sid => inferInstance
  | .pid => inferInstance

/-- Multipermutation symbol-invariant deletion $\mathrm{del}^{\mathrm{SID}}_I(x)$. -/
def mpDelSID {k n : ℕ} (I : Finset (Fin n)) (x : Fin n → Fin k) : List (Fin k) := delSIDList I x

lemma mpDelSID_def {k n : ℕ} (I : Finset (Fin n)) (x : Fin n → Fin k) :
    mpDelSID I x = delSIDList I x := rfl

@[simp] lemma length_mpDelSID {k n : ℕ} (I : Finset (Fin n)) (x : Fin n → Fin k) :
    (mpDelSID I x).length = n - I.card := length_delSIDList I x

/-- Multipermutation permutation-invariant deletion
$\mathrm{del}^{\mathrm{PID}}_I(x) = \mathrm{mstd}(x_{[n] \setminus I})$. -/
def mpDelPID {α : Type*} [LinearOrder α] {n : ℕ} (I : Finset (Fin n)) (x : Fin n → α) : List ℕ :=
  List.ofFn (mstd (delSID I x))

lemma mpDelPID_def {α : Type*} [LinearOrder α] {n : ℕ} (I : Finset (Fin n)) (x : Fin n → α) :
    mpDelPID I x = List.ofFn (mstd (delSID I x)) := rfl

@[simp] lemma length_mpDelPID {α : Type*} [LinearOrder α] {n : ℕ} (I : Finset (Fin n))
    (x : Fin n → α) : (mpDelPID I x).length = n - I.card := by simp [mpDelPID]

/-- Exact-$s$ SID descendant set $\mathcal{D}_s^{\mathrm{SID}}(x)$ of a multipermutation word. -/
def mpSIDDescendantsExact {k n : ℕ} (s : ℕ) (x : Fin n → Fin k) : Finset (List (Fin k)) :=
  (Finset.powersetCard s (Finset.univ : Finset (Fin n))).image fun I ↦ mpDelSID I x

/-- Up-to-$t$ SID descendant set $\mathcal{D}_{\le t}^{\mathrm{SID}}(x)$. -/
def mpSIDDescendantsLe {k n : ℕ} (t : ℕ) (x : Fin n → Fin k) : Finset (List (Fin k)) :=
  (Finset.range (t + 1)).biUnion fun s ↦ mpSIDDescendantsExact s x

/-- Exact-$s$ PID descendant set $\mathcal{D}_s^{\mathrm{PID}}(x)$ of a word over a linear order. -/
def mpPIDDescendantsExact {α : Type*} [LinearOrder α] {n : ℕ} (s : ℕ) (x : Fin n → α) :
    Finset (List ℕ) :=
  (Finset.powersetCard s (Finset.univ : Finset (Fin n))).image fun I ↦ mpDelPID I x

/-- Up-to-$t$ PID descendant set $\mathcal{D}_{\le t}^{\mathrm{PID}}(x)$. -/
def mpPIDDescendantsLe {α : Type*} [LinearOrder α] {n : ℕ} (t : ℕ) (x : Fin n → α) :
    Finset (List ℕ) :=
  (Finset.range (t + 1)).biUnion fun s ↦ mpPIDDescendantsExact s x

/-- Model-parametric exact-$s$ descendant set $\mathcal{D}_s^{\mathsf x}(x)$. -/
def mpDescendantsExact {k n : ℕ} :
    (model : MPDelModel) → ℕ → (Fin n → Fin k) → Finset (MPDelOutput k model)
  | .sid, s, x => mpSIDDescendantsExact s x
  | .pid, s, x => mpPIDDescendantsExact s x

/-- Model-parametric up-to-$t$ descendant set $\mathcal{D}_{\le t}^{\mathsf x}(x)$. -/
def mpDescendantsLe {k n : ℕ} :
    (model : MPDelModel) → ℕ → (Fin n → Fin k) → Finset (MPDelOutput k model)
  | .sid, t, x => mpSIDDescendantsLe t x
  | .pid, t, x => mpPIDDescendantsLe t x

lemma mem_mpSIDDescendantsExact_iff {k n s : ℕ} {x : Fin n → Fin k} {y : List (Fin k)} :
    y ∈ mpSIDDescendantsExact s x ↔ ∃ I : Finset (Fin n), I.card = s ∧ mpDelSID I x = y := by
  simp [mpSIDDescendantsExact, Finset.mem_powersetCard]

lemma mem_mpSIDDescendantsLe_iff {k n t : ℕ} {x : Fin n → Fin k} {y : List (Fin k)} :
    y ∈ mpSIDDescendantsLe t x ↔ ∃ s ≤ t, y ∈ mpSIDDescendantsExact s x := by
  simp [mpSIDDescendantsLe]

lemma mem_mpPIDDescendantsExact_iff {α : Type*} [LinearOrder α] {n s : ℕ} {x : Fin n → α}
    {y : List ℕ} :
    y ∈ mpPIDDescendantsExact s x ↔ ∃ I : Finset (Fin n), I.card = s ∧ mpDelPID I x = y := by
  simp [mpPIDDescendantsExact, Finset.mem_powersetCard]

lemma mem_mpPIDDescendantsLe_iff {α : Type*} [LinearOrder α] {n t : ℕ} {x : Fin n → α}
    {y : List ℕ} : y ∈ mpPIDDescendantsLe t x ↔ ∃ s ≤ t, y ∈ mpPIDDescendantsExact s x := by
  simp [mpPIDDescendantsLe]

lemma mpDescendantsExact_mem_mpDescendantsLe {k n s t : ℕ} (model : MPDelModel) (hs : s ≤ t)
    {x : Fin n → Fin k} {y : MPDelOutput k model} (hy : y ∈ mpDescendantsExact model s x) :
    y ∈ mpDescendantsLe model t x := by
  cases model <;> exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr (by omega), hy⟩

lemma length_mem_mpSIDDescendantsExact {k n s : ℕ} {x : Fin n → Fin k} {y : List (Fin k)}
    (hy : y ∈ mpSIDDescendantsExact s x) : y.length = n - s := by
  obtain ⟨I, rfl, rfl⟩ := mem_mpSIDDescendantsExact_iff.mp hy; exact length_delSIDList I x

lemma length_mem_mpPIDDescendantsExact {α : Type*} [LinearOrder α] {n s : ℕ} {x : Fin n → α}
    {y : List ℕ} (hy : y ∈ mpPIDDescendantsExact s x) : y.length = n - s := by
  obtain ⟨I, rfl, rfl⟩ := mem_mpPIDDescendantsExact_iff.mp hy; simp [mpDelPID]

lemma card_mpDescendantsExact_le {k n : ℕ} (model : MPDelModel) (s : ℕ) (x : Fin n → Fin k) :
    (mpDescendantsExact model s x).card ≤ n.choose s := by
  cases model <;> exact Finset.card_image_le.trans_eq
    (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])

/-- A subset of $\mathcal{M}(\boldsymbol m)$ corrects up to $t$ SIDs if distinct codewords have
disjoint up-to-$t$ SID descendant sets. -/
def IsMPSIDCode {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (C : Finset (MultiPerm m)) : Prop :=
  (C : Set (MultiPerm m)).Pairwise fun x y ↦
    Disjoint (mpSIDDescendantsLe t x.1) (mpSIDDescendantsLe t y.1)

/-- A subset of $\mathcal{M}(\boldsymbol m)$ corrects up to $t$ PIDs if distinct codewords have
disjoint up-to-$t$ PID descendant sets. -/
def IsMPPIDCode {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (C : Finset (MultiPerm m)) : Prop :=
  (C : Set (MultiPerm m)).Pairwise fun x y ↦
    Disjoint (mpPIDDescendantsLe t x.1) (mpPIDDescendantsLe t y.1)

/-- Model-parametric multipermutation $t$-deletion code predicate. -/
def IsMPCode {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ) (t : ℕ)
    (C : Finset (MultiPerm m)) : Prop :=
  (C : Set (MultiPerm m)).Pairwise fun x y ↦
    Disjoint (mpDescendantsLe model t x.1) (mpDescendantsLe model t y.1)

lemma isMPCode_iff {k : ℕ} {model : MPDelModel} {m : Fin k → ℕ} {t : ℕ}
    {C : Finset (MultiPerm m)} : IsMPCode model m t C ↔
      (C : Set (MultiPerm m)).Pairwise fun x y ↦
        Disjoint (mpDescendantsLe model t x.1) (mpDescendantsLe model t y.1) := Iff.rfl

lemma isMPSIDCode_iff_isMPCode {k : ℕ} {m : Fin k → ℕ} {t : ℕ} {C : Finset (MultiPerm m)} :
    IsMPSIDCode m t C ↔ IsMPCode .sid m t C := Iff.rfl

lemma isMPPIDCode_iff_isMPCode {k : ℕ} {m : Fin k → ℕ} {t : ℕ} {C : Finset (MultiPerm m)} :
    IsMPPIDCode m t C ↔ IsMPCode .pid m t C := Iff.rfl

private lemma compose_delSID_subset {n s r : ℕ} {I : Finset (Fin n)} (hI : I.card = s)
    (K : Finset (Fin (n - s))) (hK : K.card = r) :
    ∃ I' : Finset (Fin n), I'.card = s + r ∧
      ∀ (hl : n - I'.card = n - s - K.card) (j : Fin (n - I'.card)),
        I'ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) j =
          Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI])
            (Kᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) (finCongr hl j)) := by
  have hIc : Iᶜ.card = n - s := by rw [Finset.card_compl, Fintype.card_fin, hI]
  have hKc : Kᶜ.card = n - s - K.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hs : s ≤ n := hI ▸ (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
  have hr : r ≤ n - s := hK ▸ (Finset.card_le_univ K).trans_eq (Fintype.card_fin (n - s))
  let S : Finset (Fin n) := Kᶜ.map (Iᶜ.orderEmbOfFin hIc).toEmbedding
  have hScard : S.card = n - s - K.card := by rw [Finset.card_map, hKc]
  refine ⟨Sᶜ, by rw [Finset.card_compl, Fintype.card_fin, hScard]; omega, fun hl j ↦ ?_⟩
  have hS'' : Sᶜᶜ.card = n - s - K.card := by rw [compl_compl, hScard]
  have hord : (Kᶜ.orderEmbOfFin hKc).trans (Iᶜ.orderEmbOfFin hIc) = Sᶜᶜ.orderEmbOfFin hS'' :=
    Finset.orderEmbOfFin_unique' hS'' fun i ↦ by
      rw [compl_compl]; exact Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem Kᶜ hKc i, rfl⟩
  rw [mpOrderEmbOfFin_cast Sᶜᶜ (by rw [Finset.card_compl, Fintype.card_fin]) hS'' j
    (finCongr hl j) rfl, ← hord]; rfl

/-- **Exact-$t$ Reduction for Multipermutation SIDs** (`mp:lem:mstd-transitivity`): for $t \le n$,
two words of length $n$ share a common up-to-$t$ SID descendant iff they share a common exact-$t$
SID descendant. -/
theorem mp_exists_common_sidDescendantLe_iff_exact {k n t : ℕ} (ht : t ≤ n)
    (x y : Fin n → Fin k) :
    (∃ w, w ∈ mpSIDDescendantsLe t x ∧ w ∈ mpSIDDescendantsLe t y) ↔
      ∃ w, w ∈ mpSIDDescendantsExact t x ∧ w ∈ mpSIDDescendantsExact t y := by
  have hsub : ∀ (u : Fin n → Fin k) (z : List (Fin k)),
      List.Sublist z (List.ofFn u) → z.length = n - t → z ∈ mpSIDDescendantsExact t u := by
    intro u z hs hlen
    obtain ⟨J, hJ⟩ := exists_finset_ofFn_subseq_eq_of_sublist u hs
    have hJc : J.card = n - t := by have := congrArg List.length hJ; simpa using this.trans hlen
    exact mem_mpSIDDescendantsExact_iff.mpr
      ⟨Jᶜ, by rw [Finset.card_compl, Fintype.card_fin, hJc]; omega,
       by rw [mpDelSID, delSIDList_eq_ofFn_subseq, compl_compl, hJ]⟩
  refine ⟨?_, fun ⟨w, hwx, hwy⟩ ↦
    ⟨w, Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t), hwx⟩,
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t), hwy⟩⟩⟩
  rintro ⟨w, hwx, hwy⟩
  simp only [mpSIDDescendantsLe, Finset.mem_biUnion, Finset.mem_range,
    mem_mpSIDDescendantsExact_iff] at hwx hwy
  obtain ⟨s₁, hs₁, I₁, hI₁, rfl⟩ := hwx; obtain ⟨s₂, _, I₂, _, hEq⟩ := hwy
  have hge : n - t ≤ (mpDelSID I₁ x).length := by rw [length_mpDelSID]; omega
  exact ⟨(mpDelSID I₁ x).take (n - t),
    hsub x _ ((List.take_sublist _ _).trans (delSIDList_sublist I₁ x))
      (by rw [List.length_take, Nat.min_eq_left hge]),
    hsub y _ ((List.take_sublist _ _).trans (hEq ▸ delSIDList_sublist I₂ y))
      (by rw [List.length_take, Nat.min_eq_left hge])⟩

/-- **Exact-$t$ Reduction for Multipermutation PIDs** (`mp:lem:mstd-transitivity`): for $t \le n$,
two words of length $n$ share a common up-to-$t$ PID descendant iff they share a common exact-$t$
PID descendant. -/
theorem mp_exists_common_pidDescendantLe_iff_exact {α : Type*} [LinearOrder α] {n t : ℕ}
    (ht : t ≤ n) (x y : Fin n → α) :
    (∃ w, w ∈ mpPIDDescendantsLe t x ∧ w ∈ mpPIDDescendantsLe t y) ↔
      ∃ w, w ∈ mpPIDDescendantsExact t x ∧ w ∈ mpPIDDescendantsExact t y := by
  refine ⟨?_, fun ⟨w, hwx, hwy⟩ ↦
    ⟨w, Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t), hwx⟩,
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t), hwy⟩⟩⟩
  rintro ⟨w, hwx, hwy⟩
  simp only [mpPIDDescendantsLe, Finset.mem_biUnion, Finset.mem_range] at hwx hwy
  obtain ⟨s₁, hs₁, hwx⟩ := hwx; obtain ⟨s₂, hs₂, hwy⟩ := hwy
  have hs : s₁ = s₂ := by
    have h1 := length_mem_mpPIDDescendantsExact hwx
    have h2 := length_mem_mpPIDDescendantsExact hwy; omega
  subst hs
  obtain ⟨I₁, hI₁, hw₁⟩ := mem_mpPIDDescendantsExact_iff.mp hwx
  obtain ⟨I₂, hI₂, hw₂⟩ := mem_mpPIDDescendantsExact_iff.mp hwy
  obtain ⟨K, -, hK⟩ := Finset.exists_subset_card_eq
    (show t - s₁ ≤ (Finset.univ : Finset (Fin (n - s₁))).card by simp; omega)
  obtain ⟨J₁, hJ₁, hord₁⟩ := compose_delSID_subset hI₁ K hK
  obtain ⟨J₂, hJ₂, hord₂⟩ := compose_delSID_subset hI₂ K hK
  have hst : s₁ + (t - s₁) = t := by omega
  refine ⟨mpDelPID J₁ x, mem_mpPIDDescendantsExact_iff.mpr ⟨J₁, hJ₁.trans hst, rfl⟩,
    mem_mpPIDDescendantsExact_iff.mpr ⟨J₂, hJ₂.trans hst, ?_⟩⟩
  have hl₁ : n - J₁.card = n - s₁ - K.card := by omega
  have hl₂ : n - J₂.card = n - s₁ - K.card := by omega
  have hlen : n - J₂.card = n - J₁.card := by omega
  have hget : ∀ r : Fin (n - s₁),
      mstd (delSID I₁ x) ⟨r.val, by have := r.isLt; omega⟩ =
        mstd (delSID I₂ y) ⟨r.val, by have := r.isLt; omega⟩ := fun r ↦ by
    have h := congrArg (fun l : List ℕ ↦ l[r.val]?) (hw₁.trans hw₂.symm)
    have hr1 : r.val < n - I₁.card := by have := r.isLt; omega
    have hr2 : r.val < n - I₂.card := by have := r.isLt; omega
    simpa [mpDelPID, hr1, hr2] using h
  have hIc1 : I₁ᶜ.card = n - I₁.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hIc1' : I₁ᶜ.card = n - s₁ := by rw [hIc1, hI₁]
  have hIc2 : I₂ᶜ.card = n - I₂.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hIc2' : I₂ᶜ.card = n - s₁ := by rw [hIc2, hI₂]
  have hmstd : mstd (delSID J₂ y) = mstd (delSID J₁ x ∘ finCongr hlen) :=
    mstd_eq_of_lt_iff fun a b ↦ by
      simp only [Function.comp_apply, delSID_apply, hord₂ hl₂, hord₁ hl₁]
      let p := Kᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) (finCongr hl₂ a)
      let q := Kᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) (finCongr hl₂ b)
      have hpa : finCongr hl₁ (finCongr hlen a) = finCongr hl₂ a := Fin.ext rfl
      have hqb : finCongr hl₁ (finCongr hlen b) = finCongr hl₂ b := Fin.ext rfl
      rw [hpa, hqb]
      have h1 := mstd_lt_iff (delSID I₁ x) ⟨p.val, by have := p.isLt; omega⟩
        ⟨q.val, by have := q.isLt; omega⟩
      have h2 := mstd_lt_iff (delSID I₂ y) ⟨p.val, by have := p.isLt; omega⟩
        ⟨q.val, by have := q.isLt; omega⟩
      rw [hget p, hget q] at h1
      have hiff := h2.symm.trans h1
      simp only [delSID_apply] at hiff
      rwa [mpOrderEmbOfFin_cast I₁ᶜ hIc1 hIc1' (⟨p.val, by have := p.isLt; omega⟩ : Fin _) p rfl,
        mpOrderEmbOfFin_cast I₁ᶜ hIc1 hIc1' (⟨q.val, by have := q.isLt; omega⟩ : Fin _) q rfl,
        mpOrderEmbOfFin_cast I₂ᶜ hIc2 hIc2' (⟨p.val, by have := p.isLt; omega⟩ : Fin _) p rfl,
        mpOrderEmbOfFin_cast I₂ᶜ hIc2 hIc2' (⟨q.val, by have := q.isLt; omega⟩ : Fin _) q rfl]
        at hiff
  refine List.ext_getElem (by simp [mpDelPID, hlen]) fun i hi₁ _ ↦ ?_
  simp only [mpDelPID, List.getElem_ofFn]
  rw [congrFun hmstd ⟨i, by simpa [mpDelPID] using hi₁⟩, mstd_comp_equiv]; rfl

/-! ### 3. Stable Lift, Block-Increasing Space, and Commutation (`mp:lem:stable-lift`) -/

/-- Canonical stable lift $\mathrm{Lift}(u) \in \mathcal{S}_s$ (`mp:eq:stable-lift`), breaking ties
left-to-right via `std`. -/
def stableLift {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α) : Equiv.Perm (Fin s) := std u

lemma stableLift_def {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α) :
    stableLift u = std u := rfl

lemma stableLift_lt_iff {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α) (i j : Fin s) :
    stableLift u i < stableLift u j ↔ u i < u j ∨ (u i = u j ∧ i < j) := std_lt_iff u i j

/-- Explicit 0-indexed rank formula matching `mp:eq:stable-lift`:
$\mathrm{Lift}(u)_i = |\{j : u_j < u_i\}| + |\{j < i : u_j = u_i\}|$. -/
theorem stableLift_val_eq {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α) (i : Fin s) :
    (stableLift u i).val =
      (Finset.univ.filter fun j : Fin s ↦ u j < u i).card +
        (Finset.univ.filter fun j : Fin s ↦ j < i ∧ u j = u i).card := by
  have h1 : (stableLift u i).val =
      (Finset.univ.filter fun j : Fin s ↦ stableLift u j < stableLift u i).card := by
    rw [← Fin.card_Iio]; symm
    exact Finset.card_bij (fun j _ ↦ stableLift u j) (fun _ hj ↦ by simpa using hj)
      (fun _ _ _ _ h ↦ (stableLift u).injective h)
      (fun r hr ↦ ⟨(stableLift u).symm r, by simpa using hr, by simp⟩)
  have hsplit : (Finset.univ.filter fun j : Fin s ↦ stableLift u j < stableLift u i) =
      (Finset.univ.filter fun j : Fin s ↦ u j < u i) ∪
        (Finset.univ.filter fun j : Fin s ↦ j < i ∧ u j = u i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      stableLift_lt_iff]; tauto
  rw [h1, hsplit, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ (ne_of_lt hlt) heq.2)]

/-- Block-increasing permutation subspace $\mathcal{L}_{\boldsymbol m} \subseteq \mathcal{S}_n$:
permutations whose restriction to every block $B_a = [M_{a-1}, M_a)$ is strictly increasing. -/
abbrev BlockIncreasingSpace {k : ℕ} (m : Fin k → ℕ) : Type :=
  { π : Equiv.Perm (Fin (profileLen m)) //
      ∀ a : Fin k, ∀ i j : Fin (profileLen m),
        blockStart m a ≤ (π i).val → (π i).val < blockEnd m a →
        blockStart m a ≤ (π j).val → (π j).val < blockEnd m a →
        i < j → π i < π j }

lemma blockOf_stableLift {k : ℕ} {m : Fin k → ℕ} (x : MultiPerm m)
    (i : Fin (profileLen m)) : blockOf m (stableLift x.1 i) = x.1 i := by
  rw [blockOf_eq_iff, stableLift_val_eq]
  have hlt_card : (Finset.univ.filter fun j : Fin (profileLen m) ↦ x.1 j < x.1 i).card =
      blockStart m (x.1 i) := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin (profileLen m))))
      (t := Finset.univ.filter (· < x.1 i)) (g := x.1)
    rw [show (Finset.univ.filter fun j : Fin (profileLen m) ↦
        x.1 j ∈ Finset.univ.filter (· < x.1 i)) =
        Finset.univ.filter fun j : Fin (profileLen m) ↦ x.1 j < x.1 i by ext j; simp] at h
    rw [← h, blockStart]; exact Finset.sum_congr rfl fun a _ ↦ x.2 a
  have heq_lt : (Finset.univ.filter fun j : Fin (profileLen m) ↦ j < i ∧ x.1 j = x.1 i).card <
      m (x.1 i) := by
    rw [← x.2 (x.1 i), symCount]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩,
       fun heq ↦ by
        have hmem : i ∈ Finset.univ.filter fun j : Fin (profileLen m) ↦ x.1 j = x.1 i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
        rw [← heq] at hmem
        exact lt_irrefl i (Finset.mem_filter.mp hmem).2.1⟩)
  rw [hlt_card]; exact ⟨Nat.le_add_right _ _, by unfold blockEnd; omega⟩

/-- The stable lift of every $x \in \mathcal{M}(\boldsymbol m)$ lies in
$\mathcal{L}_{\boldsymbol m}$ (`mp:lem:stable-lift`). -/
theorem stableLift_mem_blockIncreasing {k : ℕ} {m : Fin k → ℕ} (x : MultiPerm m) :
    ∀ a : Fin k, ∀ i j : Fin (profileLen m),
      blockStart m a ≤ (stableLift x.1 i).val → (stableLift x.1 i).val < blockEnd m a →
      blockStart m a ≤ (stableLift x.1 j).val → (stableLift x.1 j).val < blockEnd m a →
      i < j → stableLift x.1 i < stableLift x.1 j := fun a i j hi1 hi2 hj1 hj2 hij ↦
  (stableLift_lt_iff x.1 i j).mpr (Or.inr
    ⟨((blockOf_stableLift x i).symm.trans ((blockOf_eq_iff m _ a).mpr ⟨hi1, hi2⟩)).trans
       ((blockOf_stableLift x j).symm.trans ((blockOf_eq_iff m _ a).mpr ⟨hj1, hj2⟩)).symm, hij⟩)

lemma eq_stableLift_of_lt_iff {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α)
    {π : Equiv.Perm (Fin s)}
    (hπ : ∀ i j : Fin s, π i < π j ↔ u i < u j ∨ (u i = u j ∧ i < j)) :
    π = stableLift u := by
  let e : Fin s ≃o Fin s :=
    { toEquiv := π.symm.trans (stableLift u)
      map_rel_iff' := fun {a b} ↦ by
        rcases eq_or_ne (π.symm a) (π.symm b) with h | _
        · obtain rfl := π.symm.injective h; simp
        · simp only [Equiv.trans_apply]
          rw [le_iff_lt_or_eq, le_iff_lt_or_eq,
            ← (hπ _ _).trans (stableLift_lt_iff u _ _).symm]
          simp [(stableLift u).injective.eq_iff, π.symm.injective.eq_iff] }
  ext1 i
  simpa [e] using (congrArg (fun f : Fin s ≃o Fin s ↦ f (π i))
    (Subsingleton.elim e (OrderIso.refl (Fin s)))).symm

/-- **Stable-Lift Bijection** (`mp:lem:stable-lift`): $\mathrm{Lift}$ restricts to a bijection
between $\mathcal{M}(\boldsymbol m)$ and $\mathcal{L}_{\boldsymbol m}$. -/
def stableLiftEquiv {k : ℕ} (m : Fin k → ℕ) : MultiPerm m ≃ BlockIncreasingSpace m where
  toFun x := ⟨stableLift x.1, stableLift_mem_blockIncreasing x⟩
  invFun π := ⟨fun i ↦ blockOf m (π.1 i), fun a ↦
    (symCount_comp_perm (blockOf m) π.1 a).trans (symCount_blockOf m a)⟩
  left_inv x := Subtype.ext (funext fun i ↦ blockOf_stableLift x i)
  right_inv π := by
    apply Subtype.ext; symm
    refine eq_stableLift_of_lt_iff (fun i ↦ blockOf m (π.1 i)) fun i j ↦ ?_
    have hi := (blockOf_eq_iff m (π.1 i) _).mp rfl
    have hj := (blockOf_eq_iff m (π.1 j) _).mp rfl
    constructor
    · intro hlt
      rcases lt_trichotomy (blockOf m (π.1 i)) (blockOf m (π.1 j)) with h | heq | h
      · exact Or.inl h
      · refine Or.inr ⟨heq, ?_⟩
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hij
        · exact absurd hlt (lt_irrefl _)
        · exact absurd (π.2 _ j i (heq ▸ hj.1) (heq ▸ hj.2) hi.1 hi.2 hji) (lt_asymm hlt)
      · have := blockEnd_le_blockStart_of_lt m h; have : (π.1 i).val < (π.1 j).val := hlt; omega
    · rintro (h | ⟨heq, hij⟩)
      · have := blockEnd_le_blockStart_of_lt m h; exact Fin.lt_def.mpr (by omega)
      · exact π.2 _ i j hi.1 hi.2 (heq ▸ hj.1) (heq ▸ hj.2) hij

/-- Injectivity of `stableLift` on $\mathcal{M}(\boldsymbol m)$. -/
theorem stableLift_injective_on_multiPerm {k : ℕ} (m : Fin k → ℕ) :
    Function.Injective (fun x : MultiPerm m ↦ stableLift x.1) := fun _ _ h ↦
  (stableLiftEquiv m).injective (Subtype.ext h)

/-- **Stable-Lift Commutation** (`mp:lem:stable-lift`, `eq:lift-commutation`):
$\mathrm{Lift}(\mathrm{mstd}(u_J)) = \mathrm{std}(\mathrm{Lift}(u)_J)$. -/
theorem stableLift_mstd_subseq {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α)
    (J : Finset (Fin s)) :
    stableLift (mstd (subseq u J)) = std (subseq (stableLift u) J) :=
  eq_std_of_lt_iff (subseq_injective (stableLift u).injective J) fun i j ↦ by
    rw [stableLift_lt_iff, mstd_lt_iff, mstd_eq_iff, subseq_apply, subseq_apply, subseq_apply,
      subseq_apply, stableLift_lt_iff, (J.orderEmbOfFin rfl).lt_iff_lt]

/-- If $y \in \mathcal{D}_s^{\mathrm{PID}}(x)$, then $\mathrm{Lift}(y)$ lies in the permutation
PID descendant set $\mathcal{D}_s^{\mathrm{PID}}(\mathrm{Lift}(x))$ (`mp:lem:stable-lift`). -/
theorem stableLift_delPID_mem {α : Type*} [LinearOrder α] {n s : ℕ} {x : Fin n → α}
    {y : List ℕ} (hy : y ∈ mpPIDDescendantsExact s x) :
    (finCongr (length_mem_mpPIDDescendantsExact hy)).permCongr y.stdPerm ∈
      pidDescendantsExact s (stableLift x) := by
  obtain ⟨I, rfl, rfl⟩ := mem_mpPIDDescendantsExact_iff.mp hy
  rw [mem_pidDescendantsExact_iff]; refine ⟨I, rfl, ?_⟩
  have hIc : Iᶜ.card = n - I.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hlen : (mpDelPID I x).length = n - I.card := by simp [mpDelPID]
  have hinj : Function.Injective (fun i : Fin (n - I.card) ↦
      stableLift x (Iᶜ.orderEmbOfFin hIc i)) :=
    (stableLift x).injective.comp (Iᶜ.orderEmbOfFin hIc).injective
  refine (eq_std_of_lt_iff hinj fun i j ↦ ?_).trans (eq_std_of_lt_iff hinj fun i j ↦ ?_).symm
  · change delPID I (stableLift x) i < delPID I (stableLift x) j ↔ _
    rw [delPID_def, std_lt_iff_of_injective (delSID_injective I (stableLift x).injective)]; rfl
  · change (mpDelPID I x).stdPerm ((finCongr hlen).symm i) <
      (mpDelPID I x).stdPerm ((finCongr hlen).symm j) ↔ _
    rw [List.stdPerm_lt_iff]
    have hget : ∀ k : Fin (n - I.card),
        (mpDelPID I x).get ((finCongr hlen).symm k) = mstd (delSID I x) k := fun k ↦ by
      simp only [mpDelPID, List.get_eq_getElem, List.getElem_ofFn]; rfl
    rw [hget i, hget j, mstd_lt_iff, mstd_eq_iff, delSID_apply, delSID_apply, stableLift_lt_iff,
      (Iᶜ.orderEmbOfFin hIc).lt_iff_lt]; rfl

private lemma list_ofFn_comp_finCongr {a b : ℕ} (h : a = b) (f : Fin b → ℕ) :
    List.ofFn (f ∘ finCongr h) = List.ofFn f := by subst h; rfl

/-- Worked example from §5.1 (`main_paper/multipermutation.tex`): for $k = 3$,
$\boldsymbol m = (2, 2, 2)$, $u = (1, 0, 2, 0, 1, 2)$ (0-indexed), and surviving positions
$J = \{1, 2, 3, 5\}$, we have $u \in \mathcal{M}(\boldsymbol m)$,
$\mathrm{Lift}(u) = (2, 0, 4, 1, 3, 5)$, $\mathrm{mstd}(u_J) = (0, 1, 0, 1)$, and
$\mathrm{Lift}(\mathrm{mstd}(u_J)) = \mathrm{std}(\mathrm{Lift}(u)_J) = (0, 2, 1, 3)$. -/
theorem example_stableLift_multiperm :
    let m : Fin 3 → ℕ := ![2, 2, 2]
    let u : Fin 6 → Fin 3 := ![1, 0, 2, 0, 1, 2]
    let J : Finset (Fin 6) := {1, 2, 3, 5}
    (∀ a : Fin 3, symCount u a = m a) ∧
      List.ofFn (fun i ↦ (stableLift u i).val) = [2, 0, 4, 1, 3, 5] ∧
      List.ofFn (mstd (subseq u J)) = [0, 1, 0, 1] ∧
      List.ofFn (fun i ↦ (stableLift (mstd (subseq u J)) i).val) = [0, 2, 1, 3] ∧
      stableLift (mstd (subseq u J)) = std (subseq (stableLift u) J) := by
  let m : Fin 3 → ℕ := ![2, 2, 2]; let u : Fin 6 → Fin 3 := ![1, 0, 2, 0, 1, 2]
  let J : Finset (Fin 6) := {1, 2, 3, 5}; have hJ : J.card = 4 := by decide
  have hord : J.orderEmbOfFin hJ = OrderEmbedding.ofStrictMono (![1, 2, 3, 5] : Fin 4 → Fin 6)
      (by intro a b; fin_cases a <;> fin_cases b <;> decide) :=
    (Finset.orderEmbOfFin_unique' hJ fun i ↦ by fin_cases i <;> decide).symm
  have hsub_pt : ∀ r : Fin 4, u (J.orderEmbOfFin hJ r) = (![0, 2, 0, 2] : Fin 4 → Fin 3) r :=
    fun r ↦ by rw [hord]; fin_cases r <;> decide
  have hsub : subseq u J = (![0, 2, 0, 2] : Fin 4 → Fin 3) ∘ finCongr hJ := funext fun i ↦ by
    rw [subseq_apply, mpOrderEmbOfFin_cast J rfl hJ i (finCongr hJ i) rfl, hsub_pt]; rfl
  have hm_pt : ∀ r : Fin 4,
      mstd (![0, 2, 0, 2] : Fin 4 → Fin 3) r = (![0, 1, 0, 1] : Fin 4 → ℕ) r :=
    fun r ↦ by fin_cases r <;> decide
  have hm : mstd (subseq u J) = (![0, 1, 0, 1] : Fin 4 → ℕ) ∘ finCongr hJ := funext fun i ↦ by
    rw [hsub, mstd_comp_equiv, hm_pt]; rfl
  have hlift : (fun i : Fin 6 ↦ (stableLift u i).val) = ![2, 0, 4, 1, 3, 5] := funext fun i ↦ by
    rw [stableLift_val_eq]; fin_cases i <;> decide
  have hlift_pt : ∀ r : Fin 4,
      (stableLift (![0, 1, 0, 1] : Fin 4 → ℕ) r).val = (![0, 2, 1, 3] : Fin 4 → ℕ) r :=
    fun r ↦ by rw [stableLift_val_eq]; fin_cases r <;> decide
  have hliftJ : (fun i : Fin J.card ↦ (stableLift (mstd (subseq u J)) i).val) =
      (![0, 2, 1, 3] : Fin 4 → ℕ) ∘ finCongr hJ := by
    have heq : (finCongr hJ).symm.permCongr (stableLift (![0, 1, 0, 1] : Fin 4 → ℕ)) =
        stableLift (mstd (subseq u J)) := eq_stableLift_of_lt_iff _ fun a b ↦ by
      change stableLift (![0, 1, 0, 1] : Fin 4 → ℕ) (finCongr hJ a) <
        stableLift (![0, 1, 0, 1] : Fin 4 → ℕ) (finCongr hJ b) ↔ _
      rw [stableLift_lt_iff, hm]; rfl
    funext i; rw [← heq]; exact hlift_pt (finCongr hJ i)
  refine ⟨fun a ↦ by fin_cases a <;> decide, by rw [hlift]; decide,
    by rw [hm, list_ofFn_comp_finCongr]; decide,
    by rw [hliftJ, list_ofFn_comp_finCongr]; decide, stableLift_mstd_subseq u J⟩

/-! ### 4. Profile Ambiguity and Parent Enumeration (`mp:lem:parent-enumeration`) -/

/-- Total multiplicity weight $w_{\boldsymbol m}(A) = \sum_{a \in A} m_a$ of a symbol subset. -/
def profileWeight {k : ℕ} (m : Fin k → ℕ) (A : Finset (Fin k)) : ℕ := ∑ a ∈ A, m a

/-- Family $\mathcal{V}_s(\boldsymbol m) = \{A \subseteq [k] : w_{\boldsymbol m}(A) \le s\}$ of
symbol subsets that can vanish under $s$ deletions. -/
def vanishSets {k : ℕ} (m : Fin k → ℕ) (s : ℕ) : Finset (Finset (Fin k)) :=
  (Finset.univ : Finset (Fin k)).powerset.filter fun A ↦ profileWeight m A ≤ s

lemma mem_vanishSets_iff {k : ℕ} {m : Fin k → ℕ} {s : ℕ} {A : Finset (Fin k)} :
    A ∈ vanishSets m s ↔ ∑ a ∈ A, m a ≤ s := by simp [vanishSets, profileWeight]

/-- Profile ambiguity $B_s(\boldsymbol m) = |\mathcal{V}_s(\boldsymbol m)|$. -/
def profileAmbiguity {k : ℕ} (m : Fin k → ℕ) (s : ℕ) : ℕ := (vanishSets m s).card

lemma profileAmbiguity_def {k : ℕ} (m : Fin k → ℕ) (s : ℕ) :
    profileAmbiguity m s = (vanishSets m s).card := rfl

/-- Maximum number of simultaneously vanishing symbol classes
$\eta_s(\boldsymbol m) = \max\{|A| : A \in \mathcal{V}_s(\boldsymbol m)\}$. -/
def maxVanishCard {k : ℕ} (m : Fin k → ℕ) (s : ℕ) : ℕ := (vanishSets m s).sup Finset.card

lemma maxVanishCard_def {k : ℕ} (m : Fin k → ℕ) (s : ℕ) :
    maxVanishCard m s = (vanishSets m s).sup Finset.card := rfl

/-- Indicator $\varepsilon(\boldsymbol m) = \mathbf{1}\{\exists a, m_a = 1\}$ of whether the
composition profile contains a singleton symbol class. -/
def hasSingletonClass {k : ℕ} (m : Fin k → ℕ) : ℕ := if ∃ a : Fin k, m a = 1 then 1 else 0

lemma hasSingletonClass_eq_zero_iff {k : ℕ} (m : Fin k → ℕ) :
    hasSingletonClass m = 0 ↔ ∀ a : Fin k, m a ≠ 1 := by
  unfold hasSingletonClass; split_ifs with h
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun hall ↦ absurd h (not_exists.mpr hall)⟩
  · exact ⟨fun _ ↦ not_exists.mp h, fun _ ↦ rfl⟩

lemma hasSingletonClass_eq_one_of_ne_zero {k : ℕ} {m : Fin k → ℕ}
    (h : hasSingletonClass m ≠ 0) : hasSingletonClass m = 1 := by
  unfold hasSingletonClass at h ⊢; split_ifs at h ⊢ <;> omega

lemma empty_mem_vanishSets {k : ℕ} (m : Fin k → ℕ) (s : ℕ) : ∅ ∈ vanishSets m s := by
  simp [vanishSets, profileWeight]

lemma one_le_profileAmbiguity {k : ℕ} (m : Fin k → ℕ) (s : ℕ) : 1 ≤ profileAmbiguity m s :=
  Finset.card_pos.mpr ⟨∅, empty_mem_vanishSets m s⟩

lemma maxVanishCard_le {k : ℕ} {m : Fin k → ℕ} (hm : ∀ a : Fin k, 1 ≤ m a) (s : ℕ) :
    maxVanishCard m s ≤ s :=
  Finset.sup_le fun A hA ↦ calc
    A.card = ∑ _a ∈ A, 1 := by simp
    _ ≤ ∑ a ∈ A, m a := Finset.sum_le_sum fun a _ ↦ hm a
    _ ≤ s := (Finset.mem_filter.mp hA).2

/-- **Profile Ambiguity Upper Bound** (`eq:B-upper`, `mp:lem:parent-enumeration`):
for a positive profile $\boldsymbol m \in \mathbb{Z}_{>0}^k$,
$B_s(\boldsymbol m) \le \sum_{j=0}^{\eta_s(\boldsymbol m)} \binom{k}{j} \le
(s+1) n^{\eta_s(\boldsymbol m)}$. -/
theorem profileAmbiguity_le {k : ℕ} {m : Fin k → ℕ} (hm : ∀ a : Fin k, 1 ≤ m a) (s : ℕ) :
    profileAmbiguity m s ≤ ∑ j ∈ Finset.range (maxVanishCard m s + 1), k.choose j ∧
      ∑ j ∈ Finset.range (maxVanishCard m s + 1), k.choose j ≤
        (s + 1) * (profileLen m) ^ (maxVanishCard m s) := by
  have hsub : vanishSets m s ⊆ (Finset.range (maxVanishCard m s + 1)).biUnion fun j ↦
      Finset.powersetCard j (Finset.univ : Finset (Fin k)) := fun A hA ↦
    Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := Finset.card) hA)),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, rfl⟩⟩
  have h1 : profileAmbiguity m s ≤ ∑ j ∈ Finset.range (maxVanishCard m s + 1), k.choose j :=
    (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans_eq
      (by simp [Finset.card_powersetCard])
  have hk_le : k ≤ profileLen m :=
    (show k = ∑ _a : Fin k, 1 by simp).trans_le (Finset.sum_le_sum fun a _ ↦ hm a)
  refine ⟨h1, ?_⟩
  by_cases hn0 : profileLen m = 0
  · have hk0 : k = 0 := by omega
    subst hk0
    have hη0 : maxVanishCard m s = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun A _ ↦ by simp [Finset.eq_empty_of_isEmpty A])
    simp [hη0]
  · calc ∑ j ∈ Finset.range (maxVanishCard m s + 1), k.choose j
        ≤ ∑ _j ∈ Finset.range (maxVanishCard m s + 1), (profileLen m) ^ (maxVanishCard m s) :=
          Finset.sum_le_sum fun j hj ↦ (mpChoose_le_pow_self k j).trans <|
            (Nat.pow_le_pow_left hk_le j).trans
              (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      _ ≤ (s + 1) * (profileLen m) ^ (maxVanishCard m s) := by
          simpa using Nat.mul_le_mul_right ((profileLen m) ^ maxVanishCard m s)
            (Nat.add_le_add_right (maxVanishCard_le hm s) 1)

lemma count_mpDelSID_add {k n : ℕ} (I : Finset (Fin n)) (x : Fin n → Fin k) (a : Fin k) :
    (mpDelSID I x).count a + (I.filter fun i : Fin n ↦ x i = a).card = symCount x a := by
  have hIc : Iᶜ.card = n - I.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hcnt : (mpDelSID I x).count a = (Iᶜ.filter fun i : Fin n ↦ x i = a).card := by
    rw [← List.card_letterPositions, List.letterPositions_def]
    refine Finset.card_bij
      (fun j _ ↦ Iᶜ.orderEmbOfFin hIc ⟨j.val, by simpa [mpDelSID] using j.isLt⟩)
      (fun j hj ↦ by
        have hget : (mpDelSID I x).get j = x (Iᶜ.orderEmbOfFin hIc
            ⟨j.val, by simpa [mpDelSID] using j.isLt⟩) := by
          rw [List.get_eq_getElem]; simp [mpDelSID, delSIDList_def, delSID_apply]
        exact Finset.mem_filter.mpr
          ⟨Finset.orderEmbOfFin_mem Iᶜ hIc _, hget.symm.trans (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦
        Fin.ext (by simpa using congrArg Fin.val ((Iᶜ.orderEmbOfFin hIc).injective h)))
      (fun i hi ↦ by
        let j := (Iᶜ.orderIsoOfFin hIc).symm ⟨i, (Finset.mem_filter.mp hi).1⟩
        refine ⟨⟨j.val, by simp [mpDelSID]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          mpOrderEmbOfFin_symm_apply Iᶜ hIc _⟩
        rw [List.get_eq_getElem]; simp only [mpDelSID, delSIDList_def, List.getElem_ofFn,
          delSID_apply]
        exact (congrArg x (mpOrderEmbOfFin_symm_apply Iᶜ hIc _)).trans (Finset.mem_filter.mp hi).2)
  rw [hcnt, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter disjoint_compl_left), symCount]
  congr 1; ext i; simp [Finset.mem_compl]; tauto

/-- Insert symbols `w : Fin s → Fin k` at the positions of `I` into a surviving list `y` of length
`n - s`. -/
def insertWord {k n s : ℕ} (y : List (Fin k)) (hy : y.length = n - s)
    (w : Fin s → Fin k) (I : { S : Finset (Fin n) // S.card = s }) : Fin n → Fin k :=
  fun i ↦
    if hi : i ∈ I.1 then w ((I.1.orderIsoOfFin I.2).symm ⟨i, hi⟩)
    else y.get (finCongr hy.symm
      ((I.1ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, I.2])).symm
        ⟨i, Finset.mem_compl.mpr hi⟩))

lemma insertWord_apply {k n s : ℕ} (y : List (Fin k)) (hy : y.length = n - s)
    (w : Fin s → Fin k) (I : { S : Finset (Fin n) // S.card = s }) (i : Fin n) :
    insertWord y hy w I i =
      if hi : i ∈ I.1 then w ((I.1.orderIsoOfFin I.2).symm ⟨i, hi⟩)
      else y.get (finCongr hy.symm
        ((I.1ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, I.2])).symm
          ⟨i, Finset.mem_compl.mpr hi⟩)) := rfl

lemma get_of_mpDelSID_eq {k n s : ℕ} {I : Finset (Fin n)} (hI : I.card = s)
    {x : Fin n → Fin k} {y : List (Fin k)} (hdel : mpDelSID I x = y)
    (hIc : Iᶜ.card = n - s) (hy : y.length = n - s) (j : Fin (n - s)) :
    y.get (finCongr hy.symm j) = x (Iᶜ.orderEmbOfFin hIc j) := by
  have h1 := congrArg (fun l : List (Fin k) ↦ l[j.val]?) hdel.symm
  have hj1 : j.val < y.length := by have := j.isLt; omega
  have hj2 : j.val < n - I.card := by have := j.isLt; omega
  simp only [List.getElem?_eq_getElem hj1, mpDelSID, delSIDList_def, List.getElem?_ofFn,
    hj2, ↓reduceDIte, delSID_apply, Option.some.injEq] at h1
  simpa [List.get_eq_getElem, mpOrderEmbOfFin_cast Iᶜ _ hIc ⟨j.val, hj2⟩ j rfl] using h1

lemma exists_perm_of_mpDelSID {k : ℕ} {m : Fin k → ℕ} {s : ℕ} {y : List (Fin k)}
    (x : MultiPerm m) (I : Finset (Fin (profileLen m))) (hI : I.card = s)
    (hdel : mpDelSID I x.1 = y) :
    let δ : Fin k → ℕ := fun a ↦ m a - y.count a
    ∃ (hδ : profileLen δ = s) (σ : Equiv.Perm (Fin s)),
      ∀ j : Fin s, x.1 (I.orderEmbOfFin hI j) = blockOf δ (finCongr hδ.symm (σ j)) := by
  intro δ
  have hcnt : ∀ a : Fin k, (I.filter fun i ↦ x.1 i = a).card = δ a := fun a ↦ by
    have h := count_mpDelSID_add I x.1 a; rw [hdel, x.2 a] at h; dsimp [δ]; omega
  have hδ : profileLen δ = s := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (s := I)
      (t := (Finset.univ : Finset (Fin k))) (g := x.1)
    simp only [Finset.mem_univ, Finset.filter_true] at h
    rw [profileLen, ← hI, ← h]; exact Finset.sum_congr rfl fun a _ ↦ (hcnt a).symm
  let u : Fin (profileLen δ) → Fin k := fun j ↦ x.1 (I.orderEmbOfFin (hI.trans hδ.symm) j)
  have hu : ∀ a : Fin k, symCount u a = δ a := fun a ↦ by
    rw [← hcnt a, symCount]
    exact Finset.card_bij (fun j _ ↦ I.orderEmbOfFin (hI.trans hδ.symm) j)
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem I _ j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ (I.orderEmbOfFin _).injective h)
      (fun i hi ↦ ⟨(I.orderIsoOfFin (hI.trans hδ.symm)).symm ⟨i, (Finset.mem_filter.mp hi).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (congrArg x.1 (mpOrderEmbOfFin_symm_apply I _ _)).trans (Finset.mem_filter.mp hi).2⟩,
        mpOrderEmbOfFin_symm_apply I _ _⟩)
  refine ⟨hδ, (finCongr hδ).permCongr (stableLift u), fun j ↦ ?_⟩
  have hblk := blockOf_stableLift ⟨u, hu⟩ ((finCongr hδ).symm j)
  have hsig : finCongr hδ.symm (((finCongr hδ).permCongr (stableLift u)) j) =
      stableLift u ((finCongr hδ).symm j) := Fin.ext (by simp)
  rw [hsig, hblk]
  exact congrArg x.1 (mpOrderEmbOfFin_cast I (hI.trans hδ.symm) hI _ j rfl).symm

/-- **Parent Enumeration (Part 1: Multipermutation SID)** (`mp:lem:parent-enumeration` (i)):
every sequence of length $n - s$ has at most $s! \binom{n}{s}$ exact-$s$ SID parents in
$\mathcal{M}(\boldsymbol m)$. -/
theorem card_mpSID_parents_le {k : ℕ} (m : Fin k → ℕ) (s : ℕ) (y : List (Fin k)) :
    (Finset.univ.filter fun x : MultiPerm m ↦ y ∈ mpSIDDescendantsExact s x.1).card ≤
      s.factorial * (profileLen m).choose s := by
  set P := Finset.univ.filter fun x : MultiPerm m ↦ y ∈ mpSIDDescendantsExact s x.1
  by_cases hP : P.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hP
    obtain ⟨I₀, hI₀, hdel₀⟩ := mem_mpSIDDescendantsExact_iff.mp (Finset.mem_filter.mp hx₀).2
    have hy : y.length = profileLen m - s := by rw [← hdel₀, mpDelSID, length_delSIDList, hI₀]
    let δ : Fin k → ℕ := fun a ↦ m a - y.count a
    obtain ⟨hδ, -, -⟩ := exists_perm_of_mpDelSID x₀ I₀ hI₀ hdel₀
    let Dom := { S : Finset (Fin (profileLen m)) // S.card = s } × Equiv.Perm (Fin s)
    let g : Dom → Fin (profileLen m) → Fin k := fun p ↦
      insertWord y hy (fun j ↦ blockOf δ (finCongr hδ.symm (p.2 j))) p.1
    have hsub : P.image Subtype.val ⊆ Finset.univ.image g := fun u hu ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨I, hI, hdel⟩ := mem_mpSIDDescendantsExact_iff.mp (Finset.mem_filter.mp hx).2
      obtain ⟨_, σ, hσ⟩ := exists_perm_of_mpDelSID x I hI hdel
      refine Finset.mem_image.mpr ⟨(⟨I, hI⟩, σ), Finset.mem_univ _, funext fun i ↦ ?_⟩
      dsimp only [g, insertWord]; split_ifs with hi
      · rw [← hσ]; exact congrArg x.1 (mpOrderEmbOfFin_symm_apply I hI ⟨i, hi⟩)
      · have hIc : Iᶜ.card = profileLen m - s := by rw [Finset.card_compl, Fintype.card_fin, hI]
        rw [get_of_mpDelSID_eq hI hdel hIc hy]
        exact congrArg x.1 (mpOrderEmbOfFin_symm_apply Iᶜ hIc ⟨i, Finset.mem_compl.mpr hi⟩)
    calc P.card = (P.image Subtype.val).card :=
            (Finset.card_image_of_injective P Subtype.val_injective).symm
      _ ≤ (Finset.univ : Finset Dom).card := (Finset.card_le_card hsub).trans Finset.card_image_le
      _ = s.factorial * (profileLen m).choose s := by
            rw [Finset.card_univ, Fintype.card_prod, mpCard_subtype_card_eq, Fintype.card_perm,
              Fintype.card_fin, mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, Finset.card_empty]; exact Nat.zero_le _

/-- Uncompress a standardized PID list `y` into `Fin k` via the order-preserving bijection onto the
complement of candidate vanishing symbol set `A`. -/
def uncompressWord {k : ℕ} (A : Finset (Fin k)) (y : List ℕ) : List (Fin k) :=
  if h : ∀ c ∈ y, c < Aᶜ.card then
    y.attach.map fun ⟨c, hc⟩ ↦ Aᶜ.orderEmbOfFin rfl ⟨c, h c hc⟩
  else []

lemma exists_vanishSet_uncompressWord {k : ℕ} {m : Fin k → ℕ} {s : ℕ} {x : MultiPerm m}
    {y : List ℕ} (hy : y ∈ mpPIDDescendantsExact s x.1) :
    ∃ A ∈ vanishSets m s, uncompressWord A y ∈ mpSIDDescendantsExact s x.1 := by
  obtain ⟨I, hI, rfl⟩ := mem_mpPIDDescendantsExact_iff.mp hy
  let u := delSID I x.1; let A : Finset (Fin k) := (Finset.univ.image u)ᶜ
  have hAc : Aᶜ = Finset.univ.image u := compl_compl _
  have hA : A ∈ vanishSets m s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), ?_⟩
    have hsub : (Finset.univ.filter fun i : Fin (profileLen m) ↦ x.1 i ∈ A) ⊆ I := fun i hi ↦ by
      by_contra hni
      have hIc : Iᶜ.card = profileLen m - I.card := by rw [Finset.card_compl, Fintype.card_fin]
      let j := (Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hni⟩
      have huj : u j = x.1 i := by
        simpa [u, delSID_apply] using
          congrArg x.1 (mpOrderEmbOfFin_symm_apply Iᶜ hIc ⟨i, Finset.mem_compl.mpr hni⟩)
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hi).2)
        (huj ▸ Finset.mem_image_of_mem u (Finset.mem_univ j))
    calc profileWeight m A = ∑ a ∈ A, symCount x.1 a := Finset.sum_congr rfl fun a _ ↦ (x.2 a).symm
      _ = (Finset.univ.filter fun i ↦ x.1 i ∈ A).card :=
            Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := A) (g := x.1)
      _ ≤ s := (Finset.card_le_card hsub).trans_eq hI
  have hlt : ∀ c ∈ mpDelPID I x.1, c < Aᶜ.card := fun c hc ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc; rw [hAc, mstd]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ by
        have hmem : u j ∈ Finset.univ.image u := Finset.mem_image_of_mem u (Finset.mem_univ j)
        rw [← heq] at hmem; exact lt_irrefl (u j) (Finset.mem_filter.mp hmem).2⟩)
  have hrec : ∀ j : Fin (profileLen m - I.card),
      Aᶜ.orderEmbOfFin rfl ⟨mstd u j, hlt _ (by simp [mpDelPID, u])⟩ = u j := fun j ↦ by
    have hmem : u j ∈ Aᶜ := hAc ▸ Finset.mem_image_of_mem u (Finset.mem_univ j)
    let r := (Aᶜ.orderIsoOfFin rfl).symm ⟨u j, hmem⟩
    have hrval : r.val = mstd u j := by
      rw [← Fin.card_Iio, mstd, ← hAc]; symm
      exact Finset.card_bij
        (fun a ha ↦ (Aᶜ.orderIsoOfFin rfl).symm ⟨a, (Finset.mem_filter.mp ha).1⟩)
        (fun _ ha ↦ Finset.mem_Iio.mpr
          ((Aᶜ.orderIsoOfFin rfl).symm.lt_iff_lt.mpr (Finset.mem_filter.mp ha).2))
        (fun _ _ _ _ h ↦ congrArg Subtype.val ((Aᶜ.orderIsoOfFin rfl).symm.injective h))
        (fun t ht ↦ ⟨Aᶜ.orderEmbOfFin rfl t,
          Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem Aᶜ rfl t, by
            have h1 : ((Aᶜ.orderIsoOfFin rfl) t).1 < ((Aᶜ.orderIsoOfFin rfl) r).1 :=
              (Aᶜ.orderIsoOfFin rfl).lt_iff_lt.mpr (Finset.mem_Iio.mp ht)
            rwa [Finset.coe_orderIsoOfFin_apply, Finset.coe_orderIsoOfFin_apply,
              mpOrderEmbOfFin_symm_apply Aᶜ rfl ⟨u j, hmem⟩] at h1⟩,
          (Aᶜ.orderIsoOfFin rfl).symm_apply_apply t⟩)
    rw [show (⟨mstd u j, _⟩ : Fin Aᶜ.card) = r from Fin.ext hrval.symm]
    exact mpOrderEmbOfFin_symm_apply Aᶜ rfl ⟨u j, hmem⟩
  refine ⟨A, hA, mem_mpSIDDescendantsExact_iff.mpr ⟨I, hI, ?_⟩⟩
  rw [uncompressWord]; split_ifs
  refine List.ext_getElem (by simp [mpDelSID, mpDelPID]) fun i hi₁ _ ↦ ?_
  have hi' : i < profileLen m - I.card := by simpa [mpDelSID] using hi₁
  simp only [mpDelSID, delSIDList_def, List.getElem_ofFn, List.getElem_map, List.getElem_attach]
  have hmi : (mpDelPID I x.1)[i]'(by simpa [mpDelPID] using hi') = mstd u ⟨i, hi'⟩ := by
    simp [mpDelPID, u]
  simpa [hmi, u, delSID_apply] using (hrec ⟨i, hi'⟩).symm

/-- **Parent Enumeration (Part 2: Multipermutation PID)** (`mp:lem:parent-enumeration` (ii)):
every standardized sequence of length $n - s$ has at most $B_s(\boldsymbol m)\, s! \binom{n}{s}$
exact-$s$ PID parents in $\mathcal{M}(\boldsymbol m)$. -/
theorem card_mpPID_parents_le {k : ℕ} (m : Fin k → ℕ) (s : ℕ) (y : List ℕ) :
    (Finset.univ.filter fun x : MultiPerm m ↦ y ∈ mpPIDDescendantsExact s x.1).card ≤
      profileAmbiguity m s * (s.factorial * (profileLen m).choose s) :=
  mpCard_le_mul_of_cover (T := vanishSets m s)
    (f := fun A ↦ Finset.univ.filter fun x : MultiPerm m ↦
      uncompressWord A y ∈ mpSIDDescendantsExact s x.1)
    (fun x hx ↦ by
      obtain ⟨A, hA, hmem⟩ := exists_vanishSet_uncompressWord (Finset.mem_filter.mp hx).2
      exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem⟩⟩)
    (fun A _ ↦ card_mpSID_parents_le m s (uncompressWord A y))

end Papers.arxiv_2609_37578
