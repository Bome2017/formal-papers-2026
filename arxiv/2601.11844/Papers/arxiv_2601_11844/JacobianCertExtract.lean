module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2601_11844.JacobianCertsLarge
public import Papers.arxiv_2601_11844.JacobianK5

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Balanced Binary-Tree Extraction and Base-$2^{24}$ Packing Proofs

Provides structural specifications for balanced binary trees (`BTree`), no-carry base-$2^{24}$
Cauchy product extraction (`unpackBytes24`, `unpackColChunks`, `splitGroupTree`), certificate
metadata predicates (`CertMetaSpec`), and the bijection between canonical edge indices and
off-diagonal channel pairs (`colOfIdx`, `edgeIdxOf`).
-/

public section

namespace Papers.arxiv_2601_11844

/-! ### 1. Balanced Binary Trees and Strict Order Verification -/

lemma bTree_toList_length {α : Type} (t : BTree α) : t.toList.length = t.size := by
  induction t with
  | leaf _ => rw [BTree.toList_def, BTree.size_def]; rfl
  | node _ l r ihl ihr =>
    rw [BTree.toList_def, BTree.size_def, List.length_append, ihl, ihr]

lemma bTree_get_eq_toList {α : Type} (d : α) (t : BTree α) (hwf : t.wf = true)
    (i : ℕ) (hi : i < t.size) :
    t.get d i = t.toList[i]'(by rw [bTree_toList_length]; exact hi) := by
  induction t generalizing i with
  | leaf v =>
    have hsz : (BTree.leaf v).size = 1 := by rw [BTree.size_def]
    have hi0 : i = 0 := by omega
    subst hi0
    rw [BTree.get_def]
    dsimp only
    have hlist : (BTree.leaf v).toList = [v] := by rw [BTree.toList_def]
    simp only [hlist, List.getElem_cons_zero]
  | node ls l r ihl ihr =>
    rw [BTree.wf_def, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hwf
    rcases hwf with ⟨⟨rfl, hwfl⟩, hwfr⟩
    have hsz : (BTree.node l.size l r).size = l.size + r.size := by rw [BTree.size_def]
    have hlist : (BTree.node l.size l r).toList = l.toList ++ r.toList := by
      rw [BTree.toList_def]
    rw [BTree.get_def]
    dsimp only
    split_ifs with hlt
    · have hl : i < l.toList.length := by rw [bTree_toList_length]; exact hlt
      have hget : (BTree.node l.size l r).toList[i]'(by
          rw [bTree_toList_length]; exact hi) = l.toList[i]'hl := by
        simp only [hlist, List.getElem_append_left hl]
      rw [hget]
      exact ihl hwfl i hlt
    · have hl : l.toList.length ≤ i := by rw [bTree_toList_length]; omega
      have hget : (BTree.node l.size l r).toList[i]'(by
          rw [bTree_toList_length]; exact hi) =
          r.toList[i - l.size]'(by rw [bTree_toList_length]; omega) := by
        simp only [hlist, List.getElem_append_right hl, bTree_toList_length]
      rw [hget]
      exact ihr hwfr (i - l.size) (by omega)

lemma bTree_all_iff {α : Type} (p : α → Bool) (t : BTree α) :
    t.all p = true ↔ ∀ x ∈ t.toList, p x = true := by
  induction t with
  | leaf v =>
    rw [BTree.all_def, BTree.toList_def]
    simp
  | node _ l r ihl ihr =>
    rw [BTree.all_def, BTree.toList_def]
    simp [ihl, ihr, or_imp, forall_and]

lemma bTree_all_get {α : Type} (p : α → Bool) (d : α) (t : BTree α) (hwf : t.wf = true)
    (hall : t.all p = true) (i : ℕ) (hi : i < t.size) : p (t.get d i) = true := by
  rw [bTree_get_eq_toList d t hwf i hi]
  exact (bTree_all_iff p t).mp hall _ (List.getElem_mem _)

lemma bTree_map_size {α β : Type} (f : α → β) (t : BTree α) :
    (t.map f).size = t.size := by
  induction t with
  | leaf _ => rw [BTree.map_def, BTree.size_def]; dsimp only; rw [BTree.size_def]
  | node _ l r ihl ihr =>
    rw [BTree.map_def, BTree.size_def]
    dsimp only
    conv_rhs => rw [BTree.size_def]
    dsimp only
    rw [ihl, ihr]

lemma bTree_map_wf {α β : Type} (f : α → β) (t : BTree α) :
    (t.map f).wf = t.wf := by
  induction t with
  | leaf _ => rw [BTree.map_def, BTree.wf_def]; dsimp only; rw [BTree.wf_def]
  | node _ l r ihl ihr =>
    rw [BTree.map_def, BTree.wf_def]
    dsimp only
    conv_rhs => rw [BTree.wf_def]
    dsimp only
    rw [bTree_map_size, ihl, ihr]

lemma bTree_map_toList {α β : Type} (f : α → β) (t : BTree α) :
    (t.map f).toList = t.toList.map f := by
  induction t with
  | leaf _ => rw [BTree.map_def, BTree.toList_def]; dsimp only; rw [BTree.toList_def]; rfl
  | node _ l r ihl ihr =>
    rw [BTree.map_def, BTree.toList_def]
    dsimp only
    conv_rhs => rw [BTree.toList_def]
    dsimp only
    rw [List.map_append, ihl, ihr]

private lemma ltListNat_irrefl (a : List ℕ) : ltListNat a a = false := by
  induction a with
  | nil => rw [ltListNat_def]
  | cons x xs ih =>
    rw [ltListNat_def]
    simp [ih]

private lemma ltListNat_trans : ∀ {a b c : List ℕ},
    ltListNat a b = true → ltListNat b c = true → ltListNat a c = true
  | [], [], _, h, _ => by rw [ltListNat_def] at h; cases h
  | [], _ :: _, [], _, h => by rw [ltListNat_def] at h; cases h
  | [], _ :: _, _ :: _, _, _ => by rw [ltListNat_def]
  | _ :: _, [], _, h, _ => by rw [ltListNat_def] at h; cases h
  | _ :: _, _ :: _, [], _, h => by rw [ltListNat_def] at h; cases h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    rw [ltListNat_def] at h1 h2 ⊢
    by_cases hxy : x = y <;> by_cases hyz : y = z
    · subst hxy; subst hyz; simp only [beq_self_eq_true, ↓reduceIte] at h1 h2 ⊢
      exact ltListNat_trans h1 h2
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte] at h1
      simp only [beq_iff_eq, hyz, ↓reduceIte, decide_eq_true_eq] at h2 ⊢
      exact h2
    · subst hyz
      simp only [beq_iff_eq, hxy, ↓reduceIte, decide_eq_true_eq] at h1 ⊢
      exact h1
    · simp only [beq_iff_eq, hxy, ↓reduceIte, decide_eq_true_eq] at h1
      simp only [beq_iff_eq, hyz, ↓reduceIte, decide_eq_true_eq] at h2
      have hxz : x < z := Nat.lt_trans h1 h2
      have hne : x ≠ z := Nat.ne_of_lt hxz
      simp [hne, hxz]

private lemma ltPair_irrefl (p : ℕ × List ℕ) : ltPair p p = false := by
  simp [ltPair_def, ltListNat_irrefl]

private lemma ltPair_trans {p q r : ℕ × List ℕ}
    (hpq : ltPair p q = true) (hqr : ltPair q r = true) : ltPair p r = true := by
  rw [ltPair_def] at hpq hqr ⊢
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : q.1 = r.1
  · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at hpq hqr ⊢
    exact ltListNat_trans hpq hqr
  · simp only [beq_iff_eq, h1, ↓reduceIte] at hpq
    simp only [beq_iff_eq, h2, ↓reduceIte, decide_eq_true_eq] at hqr
    have hpr : p.1 < r.1 := h1 ▸ hqr
    simp [Nat.ne_of_lt hpr, hpr]
  · simp only [beq_iff_eq, h1, ↓reduceIte, decide_eq_true_eq] at hpq
    simp only [beq_iff_eq, h2, ↓reduceIte] at hqr
    have hpr : p.1 < r.1 := h2 ▸ hpq
    simp [Nat.ne_of_lt hpr, hpr]
  · simp only [beq_iff_eq, h1, ↓reduceIte, decide_eq_true_eq] at hpq
    simp only [beq_iff_eq, h2, ↓reduceIte, decide_eq_true_eq] at hqr
    have hpr : p.1 < r.1 := Nat.lt_trans hpq hqr
    simp [Nat.ne_of_lt hpr, hpr]

private lemma bTree_boundsSorted_spec {α : Type} (lt : α → α → Bool)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (t : BTree α) {lo hi : α} (h : t.boundsSorted lt = some (lo, hi)) :
    t.toList.Pairwise (fun a b ↦ lt a b = true) ∧
      lo ∈ t.toList ∧ hi ∈ t.toList ∧
      (∀ x ∈ t.toList, x = lo ∨ lt lo x = true) ∧
      (∀ x ∈ t.toList, x = hi ∨ lt x hi = true) := by
  induction t generalizing lo hi with
  | leaf v =>
    rw [BTree.boundsSorted_def] at h
    injection h with hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    simp [BTree.toList_def]
  | node _ l r ihl ihr =>
    rw [BTree.boundsSorted_def] at h
    cases hl : l.boundsSorted lt with
    | none => simp [hl] at h
    | some p1 =>
      cases hr : r.boundsSorted lt with
      | none => simp [hl, hr] at h
      | some p2 =>
        rcases p1 with ⟨lo1, hi1⟩
        rcases p2 with ⟨lo2, hi2⟩
        simp only [hl, hr] at h
        split_ifs at h with hlt
        injection h with hpair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        obtain ⟨hpl, hlo1, hhi1, hl_lo, hl_hi⟩ := ihl hl
        obtain ⟨hpr, hlo2, hhi2, hr_lo, hr_hi⟩ := ihr hr
        have hlo1_lo2 : lt lo1 lo2 = true := by
          rcases hl_lo hi1 hhi1 with rfl | hlt1
          · exact hlt
          · exact htrans lo1 hi1 lo2 hlt1 hlt
        have hhi1_hi2 : lt hi1 hi2 = true := by
          rcases hr_hi lo2 hlo2 with rfl | hlt2
          · exact hlt
          · exact htrans hi1 lo2 hi2 hlt hlt2
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [BTree.toList_def, List.pairwise_append]
          refine ⟨hpl, hpr, fun a ha b hb ↦ ?_⟩
          have ha' : lt a lo2 = true := by
            rcases hl_hi a ha with rfl | hlt_a
            · exact hlt
            · exact htrans a hi1 lo2 hlt_a hlt
          rcases hr_lo b hb with rfl | hlt_b
          · exact ha'
          · exact htrans a lo2 b ha' hlt_b
        · rw [BTree.toList_def, List.mem_append]; exact Or.inl hlo1
        · rw [BTree.toList_def, List.mem_append]; exact Or.inr hhi2
        · intro x hx
          rw [BTree.toList_def, List.mem_append] at hx
          rcases hx with hxl | hxr
          · exact hl_lo x hxl
          · right
            rcases hr_lo x hxr with rfl | hlt_x
            · exact hlo1_lo2
            · exact htrans lo1 lo2 x hlo1_lo2 hlt_x
        · intro x hx
          rw [BTree.toList_def, List.mem_append] at hx
          rcases hx with hxl | hxr
          · right
            rcases hl_hi x hxl with rfl | hlt_x
            · exact hhi1_hi2
            · exact htrans x hi1 hi2 hlt_x hhi1_hi2
          · exact hr_hi x hxr

lemma bTree_boundsSorted_nodup (t : BTree (ℕ × List ℕ))
    (hs : (t.boundsSorted ltPair).isSome = true) : t.toList.Nodup := by
  obtain ⟨⟨lo, hi⟩, hsome⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hpw, _⟩ := bTree_boundsSorted_spec ltPair (fun _ _ _ ↦ ltPair_trans) t hsome
  rw [List.nodup_iff_pairwise_ne]
  exact hpw.imp fun {a b} hab heq ↦ by subst heq; simp [ltPair_irrefl] at hab

/-! ### 2. Base-$2^{24}$ Packing, Unpacking, and No-Carry Cauchy Products -/

/-- Extract base-$2^{24}$ limb `i` of natural number `x`. -/
@[expose] def limb24 (x i : ℕ) : ℕ := (x / 2 ^ (24 * i)) % 2 ^ 24

/-- Predicate asserting `v` packs `len` base-$2^{24}$ limbs each strictly below `256`. -/
@[expose] def isPacked256 (len v : ℕ) : Prop :=
  v < 2 ^ (24 * len) ∧ ∀ i < len, limb24 v i < 256

private lemma sum_range_lt_pow (B k : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < k, f i < B) : ∑ i ∈ Finset.range k, f i * B ^ i < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hlt1 := ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    have hlt2 : f k + 1 ≤ B := hf k (Nat.lt_succ_self k)
    calc
      ∑ i ∈ Finset.range k, f i * B ^ i + f k * B ^ k
          < B ^ k + f k * B ^ k := Nat.add_lt_add_right hlt1 _
      _ = (1 + f k) * B ^ k := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_right _ (by omega)

lemma eq_sum_limb24_of_lt : ∀ (N v : ℕ), v < 2 ^ (24 * N) →
    v = ∑ i ∈ Finset.range N, limb24 v i * 2 ^ (24 * i)
  | 0, v, hv => by simp only [mul_zero, pow_zero, Nat.lt_one_iff] at hv; simp [hv]
  | N + 1, v, hv => by
    rw [Finset.sum_range_succ']
    have hdiv : v / 2 ^ 24 < 2 ^ (24 * N) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
        show 24 * N + 24 = 24 * (N + 1) by ring]
      exact hv
    have ih := eq_sum_limb24_of_lt N (v / 2 ^ 24) hdiv
    have hlimb0 : limb24 v 0 * 2 ^ (24 * 0) = v % 2 ^ 24 := by simp [limb24]
    have hlimb_succ : ∀ i, limb24 v (i + 1) * 2 ^ (24 * (i + 1)) =
        limb24 (v / 2 ^ 24) i * 2 ^ (24 * i) * 2 ^ 24 := by
      intro i
      simp only [limb24, Nat.div_div_eq_div_mul, ← pow_add,
        show 24 + 24 * i = 24 * (i + 1) by ring]
      ring
    simp_rw [hlimb0, hlimb_succ, ← Finset.sum_mul, ← ih]
    omega

private lemma mod_div_mod_of_mul_dvd (w a b M : ℕ) (ha : 0 < a) (hdvd : a * b ∣ M) :
    ((w % M) / a) % b = (w / a) % b := by
  obtain ⟨k, rfl⟩ := hdvd
  have hdecomp : w = w % (a * b * k) + a * b * k * (w / (a * b * k)) :=
    (Nat.mod_add_div w (a * b * k)).symm
  conv_rhs => rw [hdecomp]
  have hmul : a * b * k * (w / (a * b * k)) = a * (b * k * (w / (a * b * k))) := by ring
  rw [hmul, Nat.add_mul_div_left _ _ ha,
    show b * k * (w / (a * b * k)) = b * (k * (w / (a * b * k))) by ring,
    Nat.add_mul_mod_self_left]

private lemma cauchy_coeff_extract (L s₀ : ℕ) (D : ℕ → ℕ) (hD : ∀ s < L, D s < 2 ^ 24) :
    ((∑ s ∈ Finset.range L, D s * 2 ^ (24 * s)) / 2 ^ (24 * s₀)) % 2 ^ 24 =
      if s₀ < L then D s₀ else 0 := by
  split_ifs with hs
  · have hrange : L = s₀ + 1 + (L - s₀ - 1) := by omega
    have hsum : ∑ s ∈ Finset.range L, D s * 2 ^ (24 * s) =
        ∑ s ∈ Finset.range s₀, D s * 2 ^ (24 * s) +
        (D s₀ + 2 ^ 24 * ∑ k ∈ Finset.range (L - s₀ - 1), D (s₀ + 1 + k) * 2 ^ (24 * k)) *
          2 ^ (24 * s₀) := by
      conv_lhs => rw [hrange, Finset.sum_range_add, Finset.sum_range_succ]
      have hpow : ∀ k, 2 ^ (24 * (s₀ + 1 + k)) = 2 ^ (24 * k) * 2 ^ 24 * 2 ^ (24 * s₀) := by
        intro k; rw [← pow_add, ← pow_add]; congr 1; ring
      simp_rw [hpow]
      have hpull : ∑ k ∈ Finset.range (L - s₀ - 1),
          D (s₀ + 1 + k) * (2 ^ (24 * k) * 2 ^ 24 * 2 ^ (24 * s₀)) =
          (2 ^ 24 * ∑ k ∈ Finset.range (L - s₀ - 1), D (s₀ + 1 + k) * 2 ^ (24 * k)) *
            2 ^ (24 * s₀) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hpull]
      ring
    have hlo : ∑ s ∈ Finset.range s₀, D s * 2 ^ (24 * s) < 2 ^ (24 * s₀) := by
      have h1 : ∀ s < s₀, D s < 2 ^ 24 := fun s hs' ↦ hD s (hs'.trans hs)
      have h2 := sum_range_lt_pow (2 ^ 24) s₀ D h1
      simpa only [← pow_mul] using h2
    have hpos24 : (0 : ℕ) < 2 ^ (24 * s₀) := by positivity
    rw [hsum, add_comm (∑ s ∈ Finset.range s₀, D s * 2 ^ (24 * s)), mul_comm _ (2 ^ (24 * s₀)),
      Nat.mul_add_div hpos24, Nat.div_eq_of_lt hlo, add_zero, mul_comm (2 ^ 24),
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hD s₀ hs)]
  · have hsum_lt : ∑ s ∈ Finset.range L, D s * 2 ^ (24 * s) < 2 ^ (24 * s₀) := by
      have h1 : ∑ s ∈ Finset.range L, D s * (2 ^ 24) ^ s < (2 ^ 24) ^ L :=
        sum_range_lt_pow (2 ^ 24) L D hD
      simp only [← pow_mul] at h1
      have hpow_le : 2 ^ (24 * L) ≤ 2 ^ (24 * s₀) :=
        Nat.pow_le_pow_right (by positivity) (by omega)
      exact h1.trans_le hpow_le
    rw [Nat.div_eq_of_lt hsum_lt, Nat.zero_mod]

lemma cauchy_limb24_extract (M K s₀ : ℕ) (a b : ℕ → ℕ)
    (hD : ∀ s < M + K,
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range K, if i + j = s then a i * b j else 0) < 2 ^ 24) :
    (((∑ i ∈ Finset.range M, a i * 2 ^ (24 * i)) *
        (∑ j ∈ Finset.range K, b j * 2 ^ (24 * j))) / 2 ^ (24 * s₀)) % 2 ^ 24 =
      if s₀ < M + K then
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range K, if i + j = s₀ then a i * b j else 0
      else 0 := by
  let D : ℕ → ℕ := fun s ↦
    ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range K, if i + j = s then a i * b j else 0
  have hprod : (∑ i ∈ Finset.range M, a i * 2 ^ (24 * i)) *
      (∑ j ∈ Finset.range K, b j * 2 ^ (24 * j)) =
      ∑ s ∈ Finset.range (M + K), D s * 2 ^ (24 * s) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range K, a i * 2 ^ (24 * i) * (b j * 2 ^ (24 * j))
          = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range K,
              ∑ s ∈ Finset.range (M + K),
                (if i + j = s then a i * b j else 0) * 2 ^ (24 * s) := by
            refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
            have hij : i + j ∈ Finset.range (M + K) := by
              rw [Finset.mem_range] at hi hj ⊢; omega
            rw [Finset.sum_eq_single (i + j)]
            · simp only [↓reduceIte]
              rw [mul_assoc (a i), mul_left_comm (2 ^ (24 * i)) (b j), ← mul_assoc, ← pow_add,
                ← mul_add]
            · intro s _ hne; simp [Ne.symm hne]
            · intro hnot; exact False.elim (hnot hij)
      _ = ∑ i ∈ Finset.range M, ∑ s ∈ Finset.range (M + K), ∑ j ∈ Finset.range K,
            (if i + j = s then a i * b j else 0) * 2 ^ (24 * s) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ s ∈ Finset.range (M + K), D s * 2 ^ (24 * s) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp_rw [D, Finset.sum_mul]
  rw [hprod]
  exact cauchy_coeff_extract (M + K) s₀ D hD

private lemma unpackBytes24_eq_sum : ∀ (d k w : ℕ), k ≤ 2 ^ d →
    unpackBytes24 d k w = ∑ i ∈ Finset.range k, ((w / 2 ^ (8 * i)) % 2 ^ 8) * 2 ^ (24 * i)
  | 0, k, w, hk => by
    rw [unpackBytes24_def]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
    · simp
    · simp [show (256 : ℕ) = 2 ^ 8 by norm_num]
  | d' + 1, k, w, hk => by
    rw [unpackBytes24_def]
    by_cases hk1 : k ≤ 1
    · simp only [hk1, ↓reduceIte]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
      · simp
      · simp [show (256 : ℕ) = 2 ^ 8 by norm_num]
    · simp only [hk1, ↓reduceIte]
      set lo := k / 2
      have hlo : lo ≤ 2 ^ d' := by
        have hk2 : k ≤ 2 * 2 ^ d' := by simpa [pow_succ'] using hk
        omega
      have hhi : k - lo ≤ 2 ^ d' := by
        have hk2 : k ≤ 2 * 2 ^ d' := by simpa [pow_succ'] using hk
        omega
      have ih1 := unpackBytes24_eq_sum d' lo (w % (1 <<< (8 * lo))) hlo
      have ih2 := unpackBytes24_eq_sum d' (k - lo) (w >>> (8 * lo)) hhi
      simp only [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow] at ih1 ih2 ⊢
      rw [ih1, ih2, Finset.sum_mul]
      have h1 : ∀ i ∈ Finset.range lo,
          ((w % 2 ^ (8 * lo)) / 2 ^ (8 * i)) % 2 ^ 8 * 2 ^ (24 * i) =
            ((w / 2 ^ (8 * i)) % 2 ^ 8) * 2 ^ (24 * i) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hdvd : 2 ^ (8 * i) * 2 ^ 8 ∣ 2 ^ (8 * lo) := by
          rw [← pow_add]
          exact Nat.pow_dvd_pow 2 (by omega)
        rw [mod_div_mod_of_mul_dvd w (2 ^ (8 * i)) (2 ^ 8) (2 ^ (8 * lo)) (by positivity) hdvd]
      have h2 : ∀ j ∈ Finset.range (k - lo),
          (((w / 2 ^ (8 * lo)) / 2 ^ (8 * j)) % 2 ^ 8) * 2 ^ (24 * j) * 2 ^ (24 * lo) =
            ((w / 2 ^ (8 * (lo + j))) % 2 ^ 8) * 2 ^ (24 * (lo + j)) := by
        intro j _
        rw [Nat.div_div_eq_div_mul, ← pow_add, ← mul_add, mul_assoc, ← pow_add]
        congr 2; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
      have hsplit : k = lo + (k - lo) := by omega
      conv_rhs => rw [hsplit, Finset.sum_range_add]

private lemma isPacked256_unpackBytes24 (d k w : ℕ) (hk : k ≤ 2 ^ d) :
    isPacked256 k (unpackBytes24 d k w) := by
  rw [unpackBytes24_eq_sum d k w hk]
  have hbyte : ∀ i < k, (w / 2 ^ (8 * i)) % 2 ^ 8 < 2 ^ 24 :=
    fun i _ ↦ (Nat.mod_lt _ (by positivity)).trans (by norm_num)
  have hlt : ∑ i ∈ Finset.range k, ((w / 2 ^ (8 * i)) % 2 ^ 8) * 2 ^ (24 * i) < 2 ^ (24 * k) := by
    have h1 := sum_range_lt_pow (2 ^ 24) k (fun i ↦ (w / 2 ^ (8 * i)) % 2 ^ 8) hbyte
    simpa only [← pow_mul] using h1
  refine ⟨hlt, fun i hi ↦ ?_⟩
  rw [limb24]
  have hlext : ∀ j < k, (w / 2 ^ (8 * j)) % 2 ^ 8 < 2 ^ 24 := hbyte
  rw [cauchy_coeff_extract k i (fun j ↦ (w / 2 ^ (8 * j)) % 2 ^ 8) hlext]
  simp only [hi, ↓reduceIte]
  exact Nat.mod_lt _ (by positivity)

private lemma isPacked256_concat {l1 v1 l2 v2 : ℕ}
    (h1 : isPacked256 l1 v1) (h2 : isPacked256 l2 v2) :
    isPacked256 (l1 + l2) (v1 + v2 * 2 ^ (24 * l1)) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have hm : v2 + 1 ≤ 2 ^ (24 * l2) := h2.1
    calc
      v1 + v2 * 2 ^ (24 * l1) < 2 ^ (24 * l1) + v2 * 2 ^ (24 * l1) :=
        Nat.add_lt_add_right h1.1 _
      _ = (1 + v2) * 2 ^ (24 * l1) := by ring
      _ ≤ 2 ^ (24 * l2) * 2 ^ (24 * l1) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (24 * (l1 + l2)) := by rw [← pow_add, mul_add, add_comm (24 * l2)]
  · rw [limb24]
    by_cases hil : i < l1
    · have hexp : 24 * l1 = 24 * i + (24 + 24 * (l1 - i - 1)) := by omega
      have hmul : v2 * 2 ^ (24 * l1) =
          2 ^ (24 * i) * (2 ^ 24 * (v2 * 2 ^ (24 * (l1 - i - 1)))) := by
        rw [hexp, pow_add, pow_add]; ring
      rw [hmul, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact h1.2 i hil
    · have hexp : 24 * i = 24 * l1 + 24 * (i - l1) := by omega
      have hdiv2 : (v1 + v2 * 2 ^ (24 * l1)) / 2 ^ (24 * i) = v2 / 2 ^ (24 * (i - l1)) := by
        have hrem : 2 ^ (24 * i) = 2 ^ (24 * l1) * 2 ^ (24 * (i - l1)) := by
          rw [hexp, pow_add]
        have hsum : v1 + v2 * 2 ^ (24 * l1) =
            (v1 + (v2 % 2 ^ (24 * (i - l1))) * 2 ^ (24 * l1)) +
              2 ^ (24 * i) * (v2 / 2 ^ (24 * (i - l1))) := by
          have hvd := Nat.mod_add_div v2 (2 ^ (24 * (i - l1)))
          calc
            v1 + v2 * 2 ^ (24 * l1)
                = v1 + (v2 % 2 ^ (24 * (i - l1)) +
                    2 ^ (24 * (i - l1)) * (v2 / 2 ^ (24 * (i - l1)))) * 2 ^ (24 * l1) := by
                  conv_lhs => rw [← hvd]
            _ = (v1 + (v2 % 2 ^ (24 * (i - l1))) * 2 ^ (24 * l1)) +
                  2 ^ (24 * l1) * 2 ^ (24 * (i - l1)) * (v2 / 2 ^ (24 * (i - l1))) := by ring
            _ = _ := by rw [← hrem]
        have hlt : v1 + (v2 % 2 ^ (24 * (i - l1))) * 2 ^ (24 * l1) < 2 ^ (24 * i) := by
          have hm : v2 % 2 ^ (24 * (i - l1)) + 1 ≤ 2 ^ (24 * (i - l1)) :=
            Nat.mod_lt _ (by positivity)
          calc
            v1 + (v2 % 2 ^ (24 * (i - l1))) * 2 ^ (24 * l1)
                < 2 ^ (24 * l1) + (v2 % 2 ^ (24 * (i - l1))) * 2 ^ (24 * l1) :=
                  Nat.add_lt_add_right h1.1 _
            _ = (1 + v2 % 2 ^ (24 * (i - l1))) * 2 ^ (24 * l1) := by ring
            _ ≤ 2 ^ (24 * (i - l1)) * 2 ^ (24 * l1) := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (24 * i) := by rw [← pow_add, add_comm (24 * (i - l1)), ← hexp]
        rw [hsum, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
      rw [hdiv2]
      exact h2.2 (i - l1) (by omega)

private def sumLens : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (l, _) :: ps => l + sumLens ps

private lemma mergeChunkPairs_prop (ps : List (ℕ × ℕ))
    (hne : ps ≠ []) (hp : ∀ p ∈ ps, isPacked256 p.1 p.2) :
    mergeChunkPairs ps ≠ [] ∧
      sumLens (mergeChunkPairs ps) = sumLens ps ∧
      2 * (mergeChunkPairs ps).length ≤ ps.length + 1 ∧
      ∀ p ∈ mergeChunkPairs ps, isPacked256 p.1 p.2 := by
  match ps with
  | [] => exact False.elim (hne rfl)
  | [(l, v)] =>
    rw [mergeChunkPairs_def]
    refine ⟨by simp, rfl, by simp, hp⟩
  | (l1, v1) :: (l2, v2) :: rest =>
    rw [mergeChunkPairs_def]
    dsimp only
    have h1 : isPacked256 l1 v1 := hp (l1, v1) (by simp)
    have h2 : isPacked256 l2 v2 := hp (l2, v2) (by simp)
    by_cases hrest : rest = []
    · subst hrest
      rw [mergeChunkPairs_def]
      dsimp only
      refine ⟨by simp, ?_, by simp, ?_⟩
      · simp [sumLens]
      · intro p hp'
        simp only [List.mem_singleton] at hp'
        subst hp'
        simpa [Nat.shiftLeft_eq] using isPacked256_concat h1 h2
    · have ih := mergeChunkPairs_prop rest hrest (fun p hp' ↦ hp p (by simp [hp']))
      refine ⟨by simp, ?_, ?_, ?_⟩
      · simp only [sumLens, ih.2.1]; ring
      · have := ih.2.2.1
        simp only [List.length_cons] at this ⊢
        omega
      · intro p hp'
        simp only [List.mem_cons] at hp'
        rcases hp' with rfl | hp''
        · simpa [Nat.shiftLeft_eq] using isPacked256_concat h1 h2
        · exact ih.2.2.2 p hp''

private lemma mergeChunksLoop_prop : ∀ (d : ℕ) (ps : List (ℕ × ℕ)),
    ps ≠ [] → ps.length ≤ 2 ^ d → (∀ p ∈ ps, isPacked256 p.1 p.2) →
    isPacked256 (sumLens ps) (mergeChunksLoop d ps)
  | 0, ps, hne, hlen, hp => by
    match ps with
    | [] => exact False.elim (hne rfl)
    | [(l, v)] =>
      rw [mergeChunksLoop_def]
      simpa [sumLens] using hp (l, v) (by simp)
    | _ :: _ :: _ => simp at hlen
  | d + 1, ps, hne, hlen, hp => by
    match ps with
    | [] => exact False.elim (hne rfl)
    | [(l, v)] =>
      rw [mergeChunksLoop_def]
      simpa [sumLens] using hp (l, v) (by simp)
    | a :: b :: rest =>
      rw [mergeChunksLoop_def]
      have hm := mergeChunkPairs_prop (a :: b :: rest) hne hp
      have hlen' : (mergeChunkPairs (a :: b :: rest)).length ≤ 2 ^ d := by
        have h1 := hm.2.2.1
        have h2 : (a :: b :: rest).length ≤ 2 * 2 ^ d := by simpa [pow_succ'] using hlen
        omega
      rw [← hm.2.1]
      exact mergeChunksLoop_prop d (mergeChunkPairs (a :: b :: rest)) hm.1 hlen' hm.2.2.2

private lemma sumLens_map_zip (ls ws : List ℕ) (hlen : ws.length = ls.length) :
    sumLens ((ls.zip ws).map fun (len, w) ↦ (len, unpackBytes24 6 len w)) = ls.sum := by
  induction ls generalizing ws with
  | nil => simp [sumLens]
  | cons l ls ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [sumLens, ih ws hlen]

private lemma isPacked256_unpackColChunks (ls ws : List ℕ)
    (hsum : 0 < ls.sum) (hlen : ws.length = ls.length) (hcnt : ls.length ≤ 64)
    (hle : ls.all (· ≤ 48) = true) :
    isPacked256 ls.sum (unpackColChunks ls ws) := by
  rw [unpackColChunks_def, ← sumLens_map_zip ls ws hlen]
  have hne : ((ls.zip ws).map fun (len, w) ↦ (len, unpackBytes24 6 len w)) ≠ [] := by
    cases ls with
    | nil => simp at hsum
    | cons _ _ =>
      cases ws with
      | nil => simp at hlen
      | cons _ _ => simp
  have hlen_map : ((ls.zip ws).map fun (len, w) ↦ (len, unpackBytes24 6 len w)).length ≤ 2 ^ 6 := by
    rw [List.length_map, List.length_zip, hlen, min_self]
    exact hcnt.trans (by norm_num)
  refine mergeChunksLoop_prop 6 _ hne hlen_map fun p hp ↦ ?_
  rw [List.mem_map] at hp
  obtain ⟨⟨len, w⟩, hmem, rfl⟩ := hp
  have hmem_l : len ∈ ls := (List.of_mem_zip hmem).1
  have h48 : len ≤ 48 := by
    rw [List.all_eq_true] at hle
    simpa using hle len hmem_l
  exact isPacked256_unpackBytes24 6 len w (h48.trans (by norm_num))

private lemma isPacked256_split_lo {N cnt ls v : ℕ} (h : isPacked256 (cnt * N) v) (hls : ls ≤ cnt) :
    isPacked256 (ls * N) (v % 2 ^ (24 * N * ls)) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have heq : 24 * (ls * N) = 24 * N * ls := by ring
    rw [heq]
    exact Nat.mod_lt _ (by positivity)
  · rw [limb24]
    have hdvd : 2 ^ (24 * i) * 2 ^ 24 ∣ 2 ^ (24 * N * ls) := by
      rw [← pow_add]
      exact Nat.pow_dvd_pow 2 (by nlinarith)
    rw [mod_div_mod_of_mul_dvd v (2 ^ (24 * i)) (2 ^ 24) (2 ^ (24 * N * ls))
      (by positivity) hdvd]
    exact h.2 i (by nlinarith)

private lemma isPacked256_split_hi {N cnt ls v : ℕ} (h : isPacked256 (cnt * N) v) (hls : ls ≤ cnt) :
    isPacked256 ((cnt - ls) * N) (v / 2 ^ (24 * N * ls)) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    have heq : 24 * ((cnt - ls) * N) + 24 * N * ls = 24 * (cnt * N) := by
      have : (cnt - ls) * N + N * ls = cnt * N := by
        rw [Nat.sub_mul, mul_comm N ls, Nat.sub_add_cancel (Nat.mul_le_mul_right N hls)]
      linarith
    rw [heq]
    exact h.1
  · rw [limb24, Nat.div_div_eq_div_mul, ← pow_add,
      show 24 * N * ls + 24 * i = 24 * (ls * N + i) by ring]
    exact h.2 (ls * N + i) (by
      have : ls * N + (cnt - ls) * N = cnt * N := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hls]
      omega)

private lemma splitGroupLeafBal_spec : ∀ (d N cnt v : ℕ), 0 < cnt → cnt ≤ 2 ^ d →
    isPacked256 (cnt * N) v →
    (splitGroupLeafBal N d cnt v).wf = true ∧
      (splitGroupLeafBal N d cnt v).size = cnt ∧
      ∀ i < cnt, isPacked256 N ((splitGroupLeafBal N d cnt v).get 0 i)
  | 0, N, cnt, v, hpos, hle, hv => by
    have hcnt : cnt = 1 := by simp at hle; omega
    subst hcnt
    rw [splitGroupLeafBal_def, BTree.wf_def, BTree.size_def]
    refine ⟨rfl, rfl, fun i hi ↦ ?_⟩
    rw [BTree.get_def]
    simpa using hv
  | d + 1, N, cnt, v, hpos, hle, hv => by
    rw [splitGroupLeafBal_def]
    dsimp only
    by_cases h1 : cnt ≤ 1
    · have hcnt : cnt = 1 := by omega
      subst hcnt
      simp only [h1, ↓reduceIte]
      rw [BTree.wf_def, BTree.size_def]
      refine ⟨rfl, rfl, fun i _ ↦ ?_⟩
      rw [BTree.get_def]
      simpa using hv
    · simp only [h1, ↓reduceIte]
      set ls := cnt / 2
      set sh := 24 * N * ls
      have hcnt2 : 2 ≤ cnt := by omega
      have hls_pos : 0 < ls := by omega
      have hls_le : ls ≤ cnt := Nat.div_le_self _ _
      have hcnt_sub_pos : 0 < cnt - ls := by omega
      have hpow2 : cnt ≤ 2 * 2 ^ d := by simpa [pow_succ'] using hle
      have hls_pow : ls ≤ 2 ^ d := by omega
      have hrem_pow : cnt - ls ≤ 2 ^ d := by omega
      have hv_lo : isPacked256 (ls * N) (v % (1 <<< sh)) := by
        simpa [Nat.shiftLeft_eq] using isPacked256_split_lo hv hls_le
      have hv_hi : isPacked256 ((cnt - ls) * N) (v >>> sh) := by
        simpa [Nat.shiftRight_eq_div_pow] using isPacked256_split_hi hv hls_le
      have ih1 := splitGroupLeafBal_spec d N ls (v % (1 <<< sh)) hls_pos hls_pow hv_lo
      have ih2 := splitGroupLeafBal_spec d N (cnt - ls) (v >>> sh) hcnt_sub_pos hrem_pow hv_hi
      rw [BTree.wf_def, BTree.size_def]
      dsimp only
      rw [ih1.1, ih2.1, ih1.2.1, ih2.2.1]
      refine ⟨by simp, by omega, fun i hi ↦ ?_⟩
      rw [BTree.get_def]
      dsimp only
      split_ifs with hil
      · exact ih1.2.2 i hil
      · exact ih2.2.2 (i - ls) (by omega)

private lemma nat_le_pow_two (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by positivity)
    omega

private lemma splitGroupTree_spec (g N : ℕ) (hg : 0 < g) (t : BTree ℕ)
    (hwf : t.wf = true) (hpack : ∀ x ∈ t.toList, isPacked256 (g * N) x) :
    (splitGroupTree g N t).wf = true ∧
      (splitGroupTree g N t).size = g * t.size ∧
      ∀ i < g * t.size, isPacked256 N ((splitGroupTree g N t).get 0 i) := by
  induction t with
  | leaf v =>
    rw [splitGroupTree_def]
    dsimp only
    have hsz : (BTree.leaf v).size = 1 := by rw [BTree.size_def]
    rw [hsz, mul_one]
    have hv : isPacked256 (g * N) v := hpack v (by rw [BTree.toList_def]; simp)
    exact splitGroupLeafBal_spec g N g v hg (nat_le_pow_two g) hv
  | node ls l r ihl ihr =>
    rw [BTree.wf_def, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hwf
    rcases hwf with ⟨⟨rfl, hwfl⟩, hwfr⟩
    have hl := ihl hwfl fun x hx ↦ hpack x (by rw [BTree.toList_def]; simp [hx])
    have hr := ihr hwfr fun x hx ↦ hpack x (by rw [BTree.toList_def]; simp [hx])
    have hsz_node : (BTree.node l.size l r).size = l.size + r.size := by rw [BTree.size_def]
    rw [hsz_node, splitGroupTree_def]
    dsimp only
    have hwf_res : (BTree.node (g * l.size) (splitGroupTree g N l) (splitGroupTree g N r)).wf =
        true := by
      rw [BTree.wf_def]
      dsimp only
      rw [hl.1, hr.1, hl.2.1]
      simp
    have hsz_res : (BTree.node (g * l.size) (splitGroupTree g N l) (splitGroupTree g N r)).size =
        g * (l.size + r.size) := by
      rw [BTree.size_def]
      dsimp only
      rw [hl.2.1, hr.2.1]
      ring
    refine ⟨hwf_res, hsz_res, fun i hi ↦ ?_⟩
    rw [BTree.get_def]
    dsimp only
    split_ifs with hil
    · exact hl.2.2 i hil
    · have hi_rhs : i - g * l.size < g * r.size := by
        have hmul : g * (l.size + r.size) = g * l.size + g * r.size := Nat.mul_add _ _ _
        omega
      exact hr.2.2 (i - g * l.size) hi_rhs

/-- Unpacked structural metadata specification guaranteed by `checkCertMeta K c = true`. -/
structure CertMetaSpec (K : ℕ) (c : CertData) : Prop where
  /-- Lower dimension bound $6 \le \mathsf{K}$. -/
  hK6 : 6 ≤ K
  /-- Upper dimension bound $\mathsf{K} \le 15$. -/
  hK15 : K ≤ 15
  /-- Certificate dimension field equals `K`. -/
  hcK : c.K = K
  /-- Certificate half-load equals $\lfloor (\mathsf{K} - 1) / 2 \rfloor$. -/
  hcr : c.r = (K - 1) / 2
  /-- Certificate Schur-complement dimension equals total active columns. -/
  hcN : c.N = 2 * ((K - 1) / 2) * (if K % 2 = 0 then (K - 1) / 2 else K - 2) *
    (if K % 2 = 0 then 2 else 1)
  /-- Positive Schur-complement dimension. -/
  hcN_pos : 0 < c.N
  /-- Positive column group size. -/
  hg_pos : 0 < c.groupSz
  /-- Channel tree is well-formed. -/
  hHwf : c.HTree.wf = true
  /-- Channel tree has `K` rows. -/
  hHsz : c.HTree.size = K
  /-- Each channel row is well-formed of size `K` with entries below `241`. -/
  hHall : c.HTree.all (fun row ↦ row.wf && row.size == K && row.all (· < 241)) = true
  /-- Pair tree is well-formed. -/
  hPwf : c.PTree.wf = true
  /-- Pair tree has total count `2 * r * colCnt`. -/
  hPsz : c.PTree.size = 2 * ((K - 1) / 2) * (if K % 2 = 0 then (K - 1) / 2 else K - 2)
  /-- Pair tree leaves are strictly increasing under `ltPair`. -/
  hPsort : (c.PTree.boundsSorted ltPair).isSome = true
  /-- Every leaf in `PTree` is a canonical precoding pair for `K`. -/
  hPall : c.PTree.all (isCanonPair K) = true
  /-- Packed inverse chunk tree is well-formed. -/
  hMwf : c.MChunks.wf = true
  /-- Total packed columns equal `c.N`. -/
  hMsz : c.groupSz * c.MChunks.size = c.N
  /-- Chunk byte lengths sum to `c.groupSz * c.N`. -/
  hsum : c.chunkLens.sum = c.groupSz * c.N
  /-- Every chunk byte length is at most `48`. -/
  hle48 : c.chunkLens.all (· ≤ 48) = true
  /-- Number of chunks per leaf is at most `64`. -/
  hlen64 : c.chunkLens.length ≤ 64
  /-- Every leaf has matching chunk list length. -/
  hmall : c.MChunks.all (fun ws ↦ ws.length == c.chunkLens.length) = true

lemma checkCertMeta_spec {K : ℕ} {c : CertData} (hmeta : checkCertMeta K c = true) :
    CertMetaSpec K c := by
  rw [checkCertMeta_def] at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
  rcases hmeta with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
      h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

lemma buildColTree_spec {K : ℕ} (c : CertData) (hm : CertMetaSpec K c) :
    (buildColTree c).wf = true ∧
      (buildColTree c).size = c.N ∧
      ∀ j < c.N, isPacked256 c.N ((buildColTree c).get 0 j) := by
  rw [buildColTree_def]
  have hm_map_wf : (c.MChunks.map (unpackColChunks c.chunkLens)).wf = true := by
    rw [bTree_map_wf]; exact hm.hMwf
  have hpack : ∀ x ∈ (c.MChunks.map (unpackColChunks c.chunkLens)).toList,
      isPacked256 (c.groupSz * c.N) x := by
    intro x hx
    rw [bTree_map_toList, List.mem_map] at hx
    obtain ⟨ws, hws, rfl⟩ := hx
    have hwslen : ws.length = c.chunkLens.length := by
      have := (bTree_all_iff _ c.MChunks).mp hm.hmall ws hws
      simpa using this
    have hsum_pos : 0 < c.chunkLens.sum := by
      rw [hm.hsum]
      exact Nat.mul_pos hm.hg_pos hm.hcN_pos
    rw [← hm.hsum]
    exact isPacked256_unpackColChunks c.chunkLens ws hsum_pos hwslen hm.hlen64 hm.hle48
  have hs := splitGroupTree_spec c.groupSz c.N hm.hg_pos
    (c.MChunks.map (unpackColChunks c.chunkLens)) hm_map_wf hpack
  rw [bTree_map_size, hm.hMsz] at hs
  exact hs

/-! ### 3. Canonical Edge Indexing -/

/-- Inverse of `edgeIdxOf`, recovering the off-diagonal node pair `(u, v)` from column index
`e`. -/
@[expose] def colOfIdx (r e : ℕ) : ℕ × ℕ :=
  let m := 2 * r
  if e < m * (m - 1) then
    let u := e / (m - 1)
    let q := e % (m - 1)
    (u, if q < u then q else q + 1)
  else
    let e' := e - m * (m - 1)
    (m + e' / m, e' % m)

private lemma colOfIdx_lt (r e : ℕ) (h : e < 2 * r * (2 * r - 1)) :
    colOfIdx r e = (e / (2 * r - 1),
      if e % (2 * r - 1) < e / (2 * r - 1) then e % (2 * r - 1) else e % (2 * r - 1) + 1) := by
  simp [colOfIdx, h]

private lemma colOfIdx_ge (r e : ℕ) (h : ¬ e < 2 * r * (2 * r - 1)) :
    colOfIdx r e = (2 * r + (e - 2 * r * (2 * r - 1)) / (2 * r),
      (e - 2 * r * (2 * r - 1)) % (2 * r)) := by
  simp [colOfIdx, h]

lemma edgeIdxOf_lt {K r N u v e : ℕ} (h : edgeIdxOf K r N u v = some e) :
    e < N ∧ u < K ∧ v < 2 * r ∧ u ≠ v := by
  rw [edgeIdxOf_def] at h
  dsimp only at h
  by_cases huv : (decide (u < K) && decide (v < 2 * r) && u != v) = true
  · simp only [huv, ↓reduceIte] at h
    set idx := if u < 2 * r then u * (2 * r - 1) + (if v < u then v else v - 1)
      else 2 * r * (2 * r - 1) + (u - 2 * r) * (2 * r) + v
    by_cases hlt : idx < N
    · simp only [hlt, ↓reduceIte] at h
      injection h with he
      subst he
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at huv
      exact ⟨hlt, huv.1.1, huv.1.2, huv.2⟩
    · simp [hlt] at h
  · simp [huv] at h

lemma edgeIdxOf_colOfIdx {K r N e : ℕ} (hr : 2 ≤ r) (hmK : 2 * r ≤ K)
    (hN : N ≤ 2 * r * (K - 1)) (he : e < N) :
    (colOfIdx r e).1 < K ∧ (colOfIdx r e).2 < 2 * r ∧
      (colOfIdx r e).1 ≠ (colOfIdx r e).2 ∧
      edgeIdxOf K r N (colOfIdx r e).1 (colOfIdx r e).2 = some e := by
  set m := 2 * r
  have hm4 : 4 ≤ m := by omega
  have hm1 : 0 < m - 1 := by omega
  by_cases hlt : e < m * (m - 1)
  · rw [colOfIdx_lt r e hlt]
    dsimp only
    set u := e / (m - 1)
    set q := e % (m - 1)
    set v := if q < u then q else q + 1
    have hu : u < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hq : q < m - 1 := Nat.mod_lt _ hm1
    have huK : u < K := hu.trans_le hmK
    have hv : v < m := by dsimp [v]; split_ifs <;> omega
    have huv : u ≠ v := by dsimp [v]; split_ifs <;> omega
    have hvu_iff : v < u ↔ q < u := by dsimp [v]; split_ifs <;> omega
    have hv_eq : (if v < u then v else v - 1) = q := by
      rw [show (if v < u then v else v - 1) = if q < u then v else v - 1 by simp only [hvu_iff]]
      dsimp [v]
      split_ifs <;> omega
    have hback : u * (m - 1) + (if v < u then v else v - 1) = e := by
      rw [hv_eq]
      dsimp [u, q]
      rw [mul_comm]
      exact Nat.div_add_mod e (m - 1)
    refine ⟨huK, hv, huv, ?_⟩
    rw [edgeIdxOf_def]
    dsimp only
    have hcond : (decide (u < K) && decide (v < 2 * r) && u != v) = true := by
      simp [huK, hv, huv, m]
    have hum : u < 2 * r := hu
    have heq_e : u * (2 * r - 1) + (if v < u then v else v - 1) = e := by simpa [m] using hback
    simp only [hcond, ↓reduceIte, hum, heq_e, he]
  · rw [colOfIdx_ge r e hlt]
    dsimp only
    set e' := e - m * (m - 1)
    set u := m + e' / m
    set v := e' % m
    have hge : m * (m - 1) ≤ e := Nat.le_of_not_lt hlt
    have he'_lt : e' < m * (K - m) := by
      have h2r : m * (K - 1) = m * (m - 1) + m * (K - m) := by
        calc
          m * (K - 1) = m * ((m - 1) + (K - m)) := by congr 1; omega
          _ = m * (m - 1) + m * (K - m) := Nat.mul_add _ _ _
      have he_lt : e < m * (m - 1) + m * (K - m) := he.trans_le (hN.trans_eq h2r)
      exact Nat.sub_lt_left_of_lt_add hge he_lt
    have hu_div : e' / m < K - m := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using he'_lt)
    have hu_def : u = m + e' / m := rfl
    have hm_eq : m = 2 * r := rfl
    have huK : u < K := by omega
    have hv : v < m := Nat.mod_lt _ (by omega)
    have hum : ¬ u < 2 * r := by dsimp [u, m]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
    have huv : u ≠ v := by dsimp [u]; omega
    have hback : m * (m - 1) + (u - m) * m + v = e := by
      have h1 : (u - m) * m + v = e' := by
        have hsub : u - m = e' / m := by dsimp [u]; omega
        rw [hsub]
        dsimp [v]
        rw [mul_comm]
        exact Nat.div_add_mod e' m
      dsimp [e'] at h1
      omega
    refine ⟨huK, hv, huv, ?_⟩
    rw [edgeIdxOf_def]
    dsimp only
    have hcond : (decide (u < K) && decide (v < 2 * r) && u != v) = true := by
      simp [huK, hv, huv, m]
    have heq_e : 2 * r * (2 * r - 1) + (u - 2 * r) * (2 * r) + v = e := by
      simpa [m] using hback
    simp only [hcond, ↓reduceIte, hum, heq_e, he]

private lemma colOfIdx_eq_of_edgeIdxOf {K r N u v e : ℕ} (hr : 2 ≤ r)
    (h : edgeIdxOf K r N u v = some e) : colOfIdx r e = (u, v) := by
  obtain ⟨heN, huK, hv, huv⟩ := edgeIdxOf_lt h
  rw [edgeIdxOf_def] at h
  dsimp only at h
  have hcond : (decide (u < K) && decide (v < 2 * r) && u != v) = true := by simp [huK, hv, huv]
  simp only [hcond, ↓reduceIte] at h
  set m := 2 * r
  by_cases hum : u < m
  · simp only [hum, ↓reduceIte] at h
    by_cases hltN : u * (m - 1) + (if v < u then v else v - 1) < N
    · simp only [hltN, ↓reduceIte] at h
      injection h with he_eq
      subst he_eq
      have hq_lt : (if v < u then v else v - 1) < m - 1 := by split_ifs <;> omega
      have hlt_prod : u * (m - 1) + (if v < u then v else v - 1) < m * (m - 1) := by
        have : (u + 1) * (m - 1) ≤ m * (m - 1) := Nat.mul_le_mul_right _ hum
        linarith
      have hdiv : (u * (m - 1) + (if v < u then v else v - 1)) / (m - 1) = u := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq_lt, zero_add]
      have hmod : (u * (m - 1) + (if v < u then v else v - 1)) % (m - 1) =
          if v < u then v else v - 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq_lt]
      rw [colOfIdx_lt r _ hlt_prod, hdiv, hmod]
      apply Prod.ext
      · rfl
      · dsimp only
        by_cases hvu : v < u
        · simp only [hvu, ↓reduceIte]
        · have hv_gt : u < v := by omega
          have h1 : ¬ v - 1 < u := by omega
          simp only [hvu, h1, ↓reduceIte]
          omega
    · simp [hltN] at h
  · simp only [hum, ↓reduceIte] at h
    by_cases hltN : m * (m - 1) + (u - m) * m + v < N
    · simp only [hltN, ↓reduceIte] at h
      injection h with he_eq
      subst he_eq
      have hge : ¬ m * (m - 1) + (u - m) * m + v < m * (m - 1) := by omega
      have he'_eq : m * (m - 1) + (u - m) * m + v - m * (m - 1) = (u - m) * m + v := by omega
      have hdiv : ((u - m) * m + v) / m = u - m := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv, zero_add]
      have hmod : ((u - m) * m + v) % m = v := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
      rw [colOfIdx_ge r _ hge, he'_eq, hdiv, hmod]
      ext
      · dsimp only; omega
      · rfl
    · simp [hltN] at h

lemma edgeIdxOf_inj {K r N u₁ v₁ u₂ v₂ e : ℕ} (hr : 2 ≤ r)
    (h1 : edgeIdxOf K r N u₁ v₁ = some e) (h2 : edgeIdxOf K r N u₂ v₂ = some e) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have heq := (colOfIdx_eq_of_edgeIdxOf hr h1).symm.trans (colOfIdx_eq_of_edgeIdxOf hr h2)
  exact Prod.mk.inj heq

/-! ### 4. Schur-Complement Coefficient Extraction Helpers -/

lemma zmod241_natCast_sub_extract {b1 b0 : ℕ} (hb0 : b0 < 241) :
    (((b1 + 241 - b0) % 241 : ℕ) : ZMod 241) = (b1 : ZMod 241) - (b0 : ZMod 241) := by
  have hle : b0 ≤ b1 + 241 := by omega
  have h241 : ((241 : ℕ) : ZMod 241) = 0 := by decide
  have h241' : (241 : ZMod 241) = 0 := by decide
  have hmod : (((b1 + 241 - b0) % 241 : ℕ) : ZMod 241) =
      ((b1 + 241 - b0 : ℕ) : ZMod 241) := by
    conv_rhs => rw [← Nat.div_add_mod (b1 + 241 - b0) 241]
    push_cast
    rw [h241', zero_mul, zero_add]
  rw [hmod, Nat.cast_sub hle, Nat.cast_add, h241, add_zero]

lemma zmod241_natCast_mod_extract (n : ℕ) : ((n % 241 : ℕ) : ZMod 241) = (n : ZMod 241) := by
  conv_rhs => rw [← Nat.div_add_mod n 241]
  push_cast
  have h241' : (241 : ZMod 241) = 0 := by decide
  rw [h241', zero_mul, zero_add]

/-- Coefficient of edge `e` contributed by one transmitter column during bit-packed Jacobian row
assembly modulo `241`. -/
def zipCoeff (K r N v p' p_piv : ℕ) (b1Row b0Row rnS : List ℕ) (e : ℕ) : ℕ :=
  match rnS, b1Row, b0Row with
  | u :: us, b1 :: b1s, b0 :: b0s =>
    (if edgeIdxOf K r N u v = some e then (b1 + 241 - b0) % 241 else 0) +
      zipCoeff K r N v p' p_piv b1s b0s us e
  | [], [b1], [b0] =>
    (if edgeIdxOf K r N p' v = some e then b1 else 0) +
      (if edgeIdxOf K r N p_piv v = some e then (241 - b0) % 241 else 0)
  | _, _, _ => 0

/-- Total coefficient of edge `e` summed over all transmitter columns `T` during bit-packed
Jacobian row assembly modulo `241`. -/
def buildRowCoeff (K r N : ℕ) (S : List ℕ) (p_piv p' : ℕ) (T : List ℕ)
    (B1 B0 : List (List ℕ)) (e : ℕ) : ℕ :=
  match T, B1, B0 with
  | v :: vs, b1c :: b1cs, b0c :: b0cs =>
    zipCoeff K r N v p' p_piv b1c b0c S e + buildRowCoeff K r N S p_piv p' vs b1cs b0cs e
  | _, _, _ => 0

lemma listZipAdd_eq_sum (K r N v p' p_piv : ℕ) : ∀ (b1Row b0Row rnS : List ℕ),
    listZipAdd K r N v p' p_piv b1Row b0Row rnS =
      ∑ e ∈ Finset.range N, zipCoeff K r N v p' p_piv b1Row b0Row rnS e * 2 ^ (24 * e)
  | b1 :: b1s, b0 :: b0s, u :: us => by
    rw [listZipAdd_def]
    dsimp only
    rw [listZipAdd_eq_sum K r N v p' p_piv b1s b0s us]
    simp_rw [zipCoeff, add_mul, Finset.sum_add_distrib]
    congr 1
    cases h : edgeIdxOf K r N u v with
    | none => simp
    | some e0 =>
      have he0 : e0 < N := (edgeIdxOf_lt h).1
      dsimp only
      rw [Nat.shiftLeft_eq]
      symm
      rw [Finset.sum_eq_single e0 (fun e _ hne ↦ by simp [Ne.symm hne])
        (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr he0)))]
      simp
  | [b1], [b0], [] => by
    rw [listZipAdd_def]
    dsimp only
    simp_rw [zipCoeff, add_mul, Finset.sum_add_distrib]
    congr 1
    · cases h1 : edgeIdxOf K r N p' v with
      | none => simp
      | some e1 =>
        have he1 : e1 < N := (edgeIdxOf_lt h1).1
        dsimp only
        rw [Nat.shiftLeft_eq]
        symm
        rw [Finset.sum_eq_single e1 (fun e _ hne ↦ by simp [Ne.symm hne])
          (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr he1)))]
        simp
    · cases h0 : edgeIdxOf K r N p_piv v with
      | none => simp
      | some e0 =>
        have he0 : e0 < N := (edgeIdxOf_lt h0).1
        dsimp only
        rw [Nat.shiftLeft_eq]
        symm
        rw [Finset.sum_eq_single e0 (fun e _ hne ↦ by simp [Ne.symm hne])
          (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr he0)))]
        simp
  | [], _, [] => by simp [listZipAdd_def, zipCoeff]
  | _ :: _ :: _, _, [] => by simp [listZipAdd_def, zipCoeff]
  | [b1], [], [] => by simp [listZipAdd_def, zipCoeff]
  | [b1], _ :: _ :: _, [] => by simp [listZipAdd_def, zipCoeff]
  | [], _, _ :: _ => by simp [listZipAdd_def, zipCoeff]
  | _ :: _, [], _ :: _ => by simp [listZipAdd_def, zipCoeff]

lemma buildRowCols_eq_sum (K r N : ℕ) (S : List ℕ) (p_piv p' : ℕ) :
    ∀ (T : List ℕ) (B1 B0 : List (List ℕ)),
    buildRowCols K r N S p_piv p' T B1 B0 =
      ∑ e ∈ Finset.range N, buildRowCoeff K r N S p_piv p' T B1 B0 e * 2 ^ (24 * e)
  | v :: vs, b1c :: b1cs, b0c :: b0cs => by
    rw [buildRowCols_def]
    dsimp only
    rw [listZipAdd_eq_sum, buildRowCols_eq_sum K r N S p_piv p' vs b1cs b0cs]
    simp_rw [buildRowCoeff, add_mul, Finset.sum_add_distrib]
  | [], _, _ => by simp [buildRowCols_def, buildRowCoeff]
  | _ :: _, [], _ => by simp [buildRowCols_def, buildRowCoeff]
  | _ :: _, _ :: _, [] => by simp [buildRowCols_def, buildRowCoeff]

private lemma zipCoeff_lt_of_nodup (K r N v p' p_piv : ℕ) (hr : 2 ≤ r) (h1 : p' ≠ p_piv) :
    ∀ (rnS b1Row b0Row : List ℕ),
    rnS.length + 1 = b1Row.length → b1Row.length = b0Row.length →
    rnS.Nodup → p' ∉ rnS → p_piv ∉ rnS →
    (∀ x ∈ b1Row, x < 241) → (∀ x ∈ b0Row, x < 241) →
    ∀ e, zipCoeff K r N v p' p_piv b1Row b0Row rnS e < 241 ∧
      (zipCoeff K r N v p' p_piv b1Row b0Row rnS e ≠ 0 →
        ∃ u ∈ p' :: p_piv :: rnS, edgeIdxOf K r N u v = some e)
  | [], [b1], [b0], _, _, _, _, _, hb1, hb0, e => by
    rw [zipCoeff]
    have hb1' : b1 < 241 := hb1 b1 (by simp)
    have hb0' : b0 < 241 := hb0 b0 (by simp)
    by_cases h1e : edgeIdxOf K r N p' v = some e <;>
      by_cases h0e : edgeIdxOf K r N p_piv v = some e
    · exact False.elim (h1 (edgeIdxOf_inj hr h1e h0e).1)
    · simp only [h1e, ↓reduceIte, h0e, add_zero]
      exact ⟨hb1', fun _ ↦ ⟨p', by simp, h1e⟩⟩
    · simp only [h1e, ↓reduceIte, h0e, zero_add]
      exact ⟨Nat.mod_lt _ (by positivity), fun _ ↦ ⟨p_piv, by simp, h0e⟩⟩
    · simp [h1e, h0e]
  | u :: us, b1 :: b1s, b0 :: b0s, hlen1, hlen2, hnd, hp'u, hppu, hb1, hb0, e => by
    rw [zipCoeff]
    obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hnd
    have hp'_us : p' ∉ us := fun h ↦ hp'u (by simp [h])
    have hpp_us : p_piv ∉ us := fun h ↦ hppu (by simp [h])
    have ih := zipCoeff_lt_of_nodup K r N v p' p_piv hr h1 us b1s b0s
      (by simpa using hlen1) (by simpa using hlen2) hus_nd hp'_us hpp_us
      (fun x hx ↦ hb1 x (by simp [hx])) (fun x hx ↦ hb0 x (by simp [hx])) e
    by_cases hue : edgeIdxOf K r N u v = some e
    · have htail0 : zipCoeff K r N v p' p_piv b1s b0s us e = 0 := by
        by_contra hne
        obtain ⟨u', hu'mem, hu'⟩ := ih.2 hne
        have hu_eq : u = u' := (edgeIdxOf_inj hr hue hu').1
        subst hu_eq
        rcases List.mem_cons.mp hu'mem with rfl | hu'mem
        · exact hp'u (by simp)
        · rcases List.mem_cons.mp hu'mem with rfl | hu'mem
          · exact hppu (by simp)
          · exact hu_not hu'mem
      simp only [hue, ↓reduceIte, htail0, add_zero]
      refine ⟨Nat.mod_lt _ (by positivity), fun _ ↦ ⟨u, by simp, hue⟩⟩
    · simp only [hue, ↓reduceIte, zero_add]
      refine ⟨ih.1, fun hne ↦ ?_⟩
      obtain ⟨u', hu'mem, hu'⟩ := ih.2 hne
      rcases List.mem_cons.mp hu'mem with rfl | hu'mem
      · exact ⟨u', by simp, hu'⟩
      · rcases List.mem_cons.mp hu'mem with rfl | hu'mem
        · exact ⟨u', by simp, hu'⟩
        · exact ⟨u', by simp [hu'mem], hu'⟩
  | [], [], _, hlen1, _, _, _, _, _, _, _ => by simp at hlen1
  | [], _ :: _, [], _, hlen2, _, _, _, _, _, _ => by simp at hlen2
  | [], _ :: _ :: _, _ :: _, hlen1, _, _, _, _, _, _, _ => by simp at hlen1
  | _ :: _, [], _, hlen1, _, _, _, _, _, _, _ => by simp at hlen1
  | _ :: _, _ :: _, [], _, hlen2, _, _, _, _, _, _ => by simp at hlen2

lemma buildRowCoeff_lt_and_supp (K r N : ℕ) (S : List ℕ) (p_piv p' : ℕ)
    (hr : 2 ≤ r) (hp' : p' ≠ p_piv) (hS_len : S.length = r - 1) (hS_nd : S.Nodup)
    (hp'S : p' ∉ S) (hppS : p_piv ∉ S) :
    ∀ (T : List ℕ) (B1 B0 : List (List ℕ)),
    T.length = B1.length → B1.length = B0.length → T.Nodup →
    (∀ row ∈ B1, row.length = r ∧ ∀ x ∈ row, x < 241) →
    (∀ row ∈ B0, row.length = r ∧ ∀ x ∈ row, x < 241) →
    ∀ e, buildRowCoeff K r N S p_piv p' T B1 B0 e < 241 ∧
      (buildRowCoeff K r N S p_piv p' T B1 B0 e ≠ 0 →
        ∃ v ∈ T, ∃ u ∈ p' :: p_piv :: S, edgeIdxOf K r N u v = some e)
  | [], [], [], _, _, _, _, _, e => by simp [buildRowCoeff]
  | v :: vs, b1c :: b1cs, b0c :: b0cs, hlen1, hlen2, hTnd, hB1, hB0, e => by
    obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hTnd
    have h1 := hB1 b1c (by simp)
    have h0 := hB0 b0c (by simp)
    have hz := zipCoeff_lt_of_nodup K r N v p' p_piv hr hp' S b1c b0c
      (by omega) (by omega) hS_nd hp'S hppS h1.2 h0.2 e
    have ih := buildRowCoeff_lt_and_supp K r N S p_piv p' hr hp' hS_len hS_nd hp'S hppS
      vs b1cs b0cs (by simpa using hlen1) (by simpa using hlen2) hvs_nd
      (fun row h ↦ hB1 row (by simp [h])) (fun row h ↦ hB0 row (by simp [h])) e
    rw [buildRowCoeff]
    by_cases hzh : zipCoeff K r N v p' p_piv b1c b0c S e = 0
    · rw [hzh, zero_add]
      refine ⟨ih.1, fun hne ↦ ?_⟩
      obtain ⟨v', hv', hrest⟩ := ih.2 hne
      exact ⟨v', by simp [hv'], hrest⟩
    · have htail0 : buildRowCoeff K r N S p_piv p' vs b1cs b0cs e = 0 := by
        by_contra hne
        obtain ⟨u, _, huv⟩ := hz.2 hzh
        obtain ⟨v', hv', u', _, huv'⟩ := ih.2 hne
        have hv_eq : v = v' := (edgeIdxOf_inj hr huv huv').2
        exact hv_not (hv_eq ▸ hv')
      rw [htail0, add_zero]
      refine ⟨hz.1, fun _ ↦ ⟨v, by simp, hz.2 hzh⟩⟩
  | [], _ :: _, _, hlen1, _, _, _, _, _ => by simp at hlen1
  | _ :: _, [], _, hlen1, _, _, _, _, _ => by simp at hlen1
  | _ :: _, _ :: _, [], _, hlen2, _, _, _, _ => by simp at hlen2

lemma buildRowCoeff_eq_sum_T (K r N : ℕ) (S : List ℕ) (p_piv p' : ℕ)
    (T : List ℕ) (B1 B0 : List (List ℕ)) (hlen1 : T.length = B1.length)
    (hlen2 : B1.length = B0.length) (e : ℕ) :
    buildRowCoeff K r N S p_piv p' T B1 B0 e =
      ∑ c ∈ Finset.range T.length,
        zipCoeff K r N (T.getD c 0) p' p_piv (B1.getD c []) (B0.getD c []) S e := by
  induction T generalizing B1 B0 with
  | nil => simp [buildRowCoeff]
  | cons v vs ih =>
    cases B1 with
    | nil => simp at hlen1
    | cons b1c b1cs =>
      cases B0 with
      | nil => simp at hlen2
      | cons b0c b0cs =>
        rw [buildRowCoeff, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [add_comm, ih b1cs b0cs (by simpa using hlen1) (by simpa using hlen2)]

lemma zipCoeff_zmod241 (K r N v p' p_piv : ℕ) (hr : 2 ≤ r) (hp' : p' ≠ p_piv) :
    ∀ (rnS b1Row b0Row : List ℕ)
      (hlen1 : rnS.length + 1 = b1Row.length) (hlen2 : b1Row.length = b0Row.length),
    rnS.Nodup → p' ∉ rnS → p_piv ∉ rnS →
    (∀ x ∈ b1Row, x < 241) → (∀ x ∈ b0Row, x < 241) →
    ∀ e, ((zipCoeff K r N v p' p_piv b1Row b0Row rnS e : ℕ) : ZMod 241) =
      (∑ a ∈ Finset.range rnS.length, if ha : a < rnS.length then
        if edgeIdxOf K r N rnS[a] v = some e then
          ((b1Row[a]'(by omega) : ZMod 241) - (b0Row[a]'(by omega) : ZMod 241))
        else 0 else 0) +
      (if edgeIdxOf K r N p' v = some e then
        (b1Row[rnS.length]'(by omega) : ZMod 241) else 0) -
      (if edgeIdxOf K r N p_piv v = some e then
        (b0Row[rnS.length]'(by omega) : ZMod 241) else 0)
  | [], [b1], [b0], _, _, _, _, _, _, hb0, e => by
    simp only [zipCoeff, List.length_nil, Finset.range_zero, Finset.sum_empty, zero_add,
      List.getElem_cons_zero, Nat.cast_add]
    have hb0' : b0 < 241 := hb0 b0 (by simp)
    split_ifs with h1 h0
    · exact False.elim (hp' (edgeIdxOf_inj hr h1 h0).1)
    · simp
    · simp only [Nat.cast_zero, zero_add]
      rw [zmod241_natCast_sub_extract (b1 := 0) hb0']
      simp
    · simp
  | u :: us, b1 :: b1s, b0 :: b0s, hlen1, hlen2, hnd, hp'u, hppu, hb1, hb0, e => by
    obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hnd
    have hp'_us : p' ∉ us := fun h ↦ hp'u (by simp [h])
    have hpp_us : p_piv ∉ us := fun h ↦ hppu (by simp [h])
    have hlen1_s : us.length + 1 = b1s.length := by simpa using hlen1
    have hlen2_s : b1s.length = b0s.length := by simpa using hlen2
    have ih := zipCoeff_zmod241 K r N v p' p_piv hr hp' us b1s b0s hlen1_s hlen2_s
      hus_nd hp'_us hpp_us (fun x hx ↦ hb1 x (by simp [hx])) (fun x hx ↦ hb0 x (by simp [hx])) e
    rw [zipCoeff, Nat.cast_add, ih]
    have hb0' : b0 < 241 := hb0 b0 (by simp)
    have hsplit_sum :
        (∑ a ∈ Finset.range (u :: us).length, if ha : a < (u :: us).length then
          if edgeIdxOf K r N (u :: us)[a] v = some e then
            (((b1 :: b1s)[a]'(by omega) : ZMod 241) -
              ((b0 :: b0s)[a]'(by omega) : ZMod 241))
          else 0 else 0) =
        (if edgeIdxOf K r N u v = some e then ((b1 : ZMod 241) - (b0 : ZMod 241)) else 0) +
        ∑ a ∈ Finset.range us.length,
          if ha : a < us.length then
            if edgeIdxOf K r N us[a] v = some e then
              ((b1s[a]'(by omega) : ZMod 241) - (b0s[a]'(by omega) : ZMod 241))
            else 0
          else 0 := by
      let term : List ℕ → List ℕ → List ℕ → ℕ → ZMod 241 := fun lS l1 l0 a ↦
        if edgeIdxOf K r N (lS.getD a 0) v = some e then
          ((l1.getD a 0 : ZMod 241) - (l0.getD a 0 : ZMod 241))
        else 0
      have hLHS :
          (∑ a ∈ Finset.range (u :: us).length, if ha : a < (u :: us).length then
            if edgeIdxOf K r N (u :: us)[a] v = some e then
              (((b1 :: b1s)[a]'(by omega) : ZMod 241) -
                ((b0 :: b0s)[a]'(by omega) : ZMod 241))
            else 0 else 0) =
          ∑ a ∈ Finset.range (us.length + 1), term (u :: us) (b1 :: b1s) (b0 :: b0s) a := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_range] at ha
        have ha' : a < (u :: us).length := ha
        have ha1 : a < (b1 :: b1s).length := by omega
        have ha0 : a < (b0 :: b0s).length := by omega
        simp only [ha', ↓reduceDIte, term, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem ha', List.getElem?_eq_getElem ha1,
          List.getElem?_eq_getElem ha0, Option.getD_some]
      have hRHS :
          (∑ a ∈ Finset.range us.length,
            if ha : a < us.length then
              if edgeIdxOf K r N us[a] v = some e then
                ((b1s[a]'(by omega) : ZMod 241) - (b0s[a]'(by omega) : ZMod 241))
              else 0 else 0) =
          ∑ a ∈ Finset.range us.length, term us b1s b0s a := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_range] at ha
        have hb1a : a < b1s.length := by omega
        have hb0a : a < b0s.length := by omega
        simp only [ha, ↓reduceDIte, term, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb1a,
          List.getElem?_eq_getElem hb0a, Option.getD_some]
      rw [hLHS, hRHS, Finset.sum_range_succ', add_comm]
      simp [term]
    rw [hsplit_sum]
    have hget_last1 : ((b1 :: b1s)[(u :: us).length]'(by omega)) =
        b1s[us.length]'(by omega) := by simp
    have hget_last0 : ((b0 :: b0s)[(u :: us).length]'(by omega)) =
        b0s[us.length]'(by omega) := by simp
    rw [hget_last1, hget_last0]
    by_cases hue : edgeIdxOf K r N u v = some e
    · simp only [hue, ↓reduceIte]
      rw [zmod241_natCast_sub_extract hb0']
      ring
    · simp only [hue, ↓reduceIte, Nat.cast_zero]
      ring
  | [], [], _, hlen1, _, _, _, _, _, _, _ => by simp at hlen1
  | [], _ :: _, [], _, hlen2, _, _, _, _, _, _ => by simp at hlen2
  | [], _ :: _ :: _, _ :: _, hlen1, _, _, _, _, _, _, _ => by simp at hlen1
  | _ :: _, [], _, hlen1, _, _, _, _, _, _, _ => by simp at hlen1
  | _ :: _, _ :: _, [], _, hlen2, _, _, _, _, _, _ => by simp at hlen2

lemma checkOneCol_extract (rowVal shift i0 N : ℕ) (rowCoeff : ℕ → ℕ)
    (tc : BTree ℕ) (j0 : ℕ)
    (hchk : checkOneCol rowVal shift i0 tc j0 = true) (hshift : shift = 24 * (N - 1))
    (hN : 0 < N) (hN_le : N ≤ 256)
    (hrow : rowVal = ∑ e ∈ Finset.range N, rowCoeff e * 2 ^ (24 * e))
    (hrow_lt : ∀ e < N, rowCoeff e < 241)
    (htc_wf : tc.wf = true)
    (htc_pack : ∀ k < tc.size, isPacked256 N (tc.get 0 k)) :
    ∀ k < tc.size,
      (∑ e ∈ Finset.range N,
        (rowCoeff e : ZMod 241) * (limb24 (tc.get 0 k) (N - 1 - e) : ZMod 241)) =
        if i0 = j0 + k then 1 else 0 := by
  induction tc generalizing j0 with
  | leaf colVal =>
    intro k hk
    have hsz : (BTree.leaf colVal).size = 1 := by rw [BTree.size_def]
    have hk0 : k = 0 := by omega
    subst hk0
    rw [checkOneCol_def] at hchk
    simp only [beq_iff_eq] at hchk
    have hget : (BTree.leaf colVal).get 0 0 = colVal := by rw [BTree.get_def]
    have hcol_pack := htc_pack 0 (by omega)
    rw [hget] at hcol_pack ⊢
    have hcol_sum : colVal = ∑ e' ∈ Finset.range N, limb24 colVal e' * 2 ^ (24 * e') :=
      eq_sum_limb24_of_lt N colVal hcol_pack.1
    have hD_lt : ∀ s < N + N,
        (∑ e ∈ Finset.range N, ∑ e' ∈ Finset.range N,
          if e + e' = s then rowCoeff e * limb24 colVal e' else 0) < 2 ^ 24 := by
      intro s _
      have hterm : ∀ e ∈ Finset.range N,
          (∑ e' ∈ Finset.range N, if e + e' = s then rowCoeff e * limb24 colVal e' else 0) ≤
            241 * 256 := by
        intro e he
        rw [Finset.mem_range] at he
        by_cases hes : e ≤ s ∧ s - e < N
        · rw [Finset.sum_eq_single (s - e) (fun e' _ hne ↦ by simp [show e + e' ≠ s by omega])
            (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hes.2)))]
          simp only [show e + (s - e) = s by omega, ↓reduceIte]
          have h1 := (hrow_lt e he).le
          have h2 := (hcol_pack.2 (s - e) hes.2).le
          nlinarith
        · have h0 : (∑ e' ∈ Finset.range N,
              if e + e' = s then rowCoeff e * limb24 colVal e' else 0) = 0 :=
            Finset.sum_eq_zero fun e' he' ↦ by
              rw [Finset.mem_range] at he'
              simp [show e + e' ≠ s by omega]
          rw [h0]; norm_num
      have hsum_le : (∑ e ∈ Finset.range N, ∑ e' ∈ Finset.range N,
          if e + e' = s then rowCoeff e * limb24 colVal e' else 0) ≤ N * (241 * 256) := by
        calc
          ∑ e ∈ Finset.range N, _ ≤ ∑ _e ∈ Finset.range N, (241 * 256) :=
            Finset.sum_le_sum fun e he ↦ hterm e he
          _ = N * (241 * 256) := by simp
      calc
        _ ≤ N * (241 * 256) := hsum_le
        _ ≤ 256 * (241 * 256) := Nat.mul_le_mul_right _ hN_le
        _ < 2 ^ 24 := by norm_num
    have hcauchy := cauchy_limb24_extract N N (N - 1) rowCoeff (limb24 colVal) hD_lt
    rw [← hrow, ← hcol_sum] at hcauchy
    have hlt_NN : N - 1 < N + N := by omega
    simp only [hlt_NN, ↓reduceIte] at hcauchy
    have hchk' : (((rowVal * colVal) / 2 ^ (24 * (N - 1))) % 2 ^ 24) % 241 =
        if i0 = j0 + 0 then 1 else 0 := by
      simpa [hshift, Nat.shiftRight_eq_div_pow, show (16777216 : ℕ) = 2 ^ 24 by norm_num] using hchk
    rw [hcauchy] at hchk'
    have hD_eq : (∑ e ∈ Finset.range N, ∑ e' ∈ Finset.range N,
        if e + e' = N - 1 then rowCoeff e * limb24 colVal e' else 0) =
        ∑ e ∈ Finset.range N, rowCoeff e * limb24 colVal (N - 1 - e) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.mem_range] at he
      rw [Finset.sum_eq_single (N - 1 - e)
        (fun e' _ hne ↦ by simp [show e + e' ≠ N - 1 by omega])
        (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]
      simp [show e + (N - 1 - e) = N - 1 by omega]
    rw [hD_eq] at hchk'
    have hcast : ((∑ e ∈ Finset.range N,
        rowCoeff e * limb24 colVal (N - 1 - e) : ℕ) : ZMod 241) =
        if i0 = j0 + 0 then 1 else 0 := by
      rw [← zmod241_natCast_mod_extract, hchk']
      split_ifs <;> simp
    simpa [Nat.cast_sum, Nat.cast_mul] using hcast
  | node ls l r ihl ihr =>
    intro k hk
    rw [BTree.wf_def, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at htc_wf
    rcases htc_wf with ⟨⟨rfl, hwfl⟩, hwfr⟩
    rw [checkOneCol_def, Bool.and_eq_true] at hchk
    have hsz_node : (BTree.node l.size l r).size = l.size + r.size := by rw [BTree.size_def]
    have hk' : k < l.size + r.size := hsz_node ▸ hk
    rw [BTree.get_def]
    dsimp only
    by_cases hlt : k < l.size
    · simp only [hlt, ↓reduceIte]
      have hl_pack : ∀ k' < l.size, isPacked256 N (l.get 0 k') := by
        intro k' hk''
        have h := htc_pack k' (by rw [hsz_node]; omega)
        rw [BTree.get_def] at h
        simpa [hk''] using h
      exact ihl j0 hchk.1 hwfl hl_pack k hlt
    · simp only [hlt, ↓reduceIte]
      have hr_pack : ∀ k' < r.size, isPacked256 N (r.get 0 k') := by
        intro k' hk''
        have h := htc_pack (l.size + k') (by rw [hsz_node]; omega)
        rw [BTree.get_def] at h
        have hnot : ¬ l.size + k' < l.size := by omega
        simpa [hnot] using h
      have hk_r : k - l.size < r.size := by omega
      have hres := ihr (j0 + l.size) hchk.2 hwfr hr_pack (k - l.size) hk_r
      have hidx : j0 + l.size + (k - l.size) = j0 + k := by omega
      rwa [hidx] at hres

end Papers.arxiv_2601_11844
