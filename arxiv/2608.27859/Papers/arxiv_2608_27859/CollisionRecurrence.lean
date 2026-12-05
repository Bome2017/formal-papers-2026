module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27859.Defs
public import Papers.arxiv_2608_27859.Moonflower

/-!
# Collision-Class Recurrence and Sumset Partition Bounds

This module formalizes the collision-class recurrence and sumset partition bounds in Section 3
(`main.tex` lines 155–196) of Sidhant Saraogi, *"Improved Subexponential Upper Bounds for
$3$-Restricted Matching Vector Families"* (`arXiv:2608.27859v1`):

- **Maximum collision class size $F_d$ (`main.tex` line 157)**:
  `maxCollisionClassCard u d = max_{w ∈ ℤ_m^n} |C_w^{(d)}|`.
- **Base case $F_1 \le 1$ (`main.tex` line 181)**: `maxCollisionClassCard_one_le` and
  `maxCollisionClassCard_one_eq_one`.
- **Maximal moonflower greedy intersection recurrence (`main.tex` lines 160–180)**:
  $F_s \le s M_s F_{s-1} \le 2 s^2 (n + 1)^s F_{s-1}$
  (`maxCollisionClassCard_le_mul_of_moonflower_bound` and
  `maxCollisionClassCard_le_two_sq_pow_mul`).
- **Explicit product and polynomial bound (`main.tex` lines 183–186)**:
  $F_s \le \prod_{d=2}^s 2 d^2 (n + 1)^d \le n^{3 s^2}$ for $s \ge 2$ and $n \ge 4$
  (`maxCollisionClassCard_le_prod` and `maxCollisionClassCard_le_pow`).
- **Partition binomial bound (`main.tex` lines 187–196)**:
  $\binom{K}{s} \le m^n F_s \le m^n n^{3 s^2}$ (`choose_le_pow_mul_maxCollisionClassCard` and
  `choose_le_pow_mul_pow_three_sq`).
-/

namespace Papers.arxiv_2608_27859

public section

/-! ## Part 1: Maximum Collision Class Size $F_d$ and Recurrence (`main.tex` lines 155–186) -/

/-- Maximum collision-class cardinality $F_d := \max_{w \in \mathbb{Z}_m^n} |C_w^{(d)}|$
(`main.tex` line 157). -/
def maxCollisionClassCard {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) (d : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin n → ZMod m)).sup fun w ↦ (collisionClass u d w).card

theorem maxCollisionClassCard_def {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) (d : ℕ) :
    maxCollisionClassCard u d =
      (Finset.univ : Finset (Fin n → ZMod m)).sup fun w ↦ (collisionClass u d w).card := by
  rfl

theorem card_collisionClass_le_maxCollisionClassCard {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) (d : ℕ) (w : Fin n → ZMod m) :
    (collisionClass u d w).card ≤ maxCollisionClassCard u d :=
  Finset.le_sup (f := fun w ↦ (collisionClass u d w).card) (Finset.mem_univ w)

theorem maxCollisionClassCard_le_iff {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) (d B : ℕ) :
    maxCollisionClassCard u d ≤ B ↔
      ∀ w : Fin n → ZMod m, (collisionClass u d w).card ≤ B := by
  unfold maxCollisionClassCard
  simp

/-- Since the vectors $u_i$ in a matching vector family are distinct, every $1$-sum collision class
has size at most $1$, so $F_1 \le 1$ (`main.tex` line 181). -/
theorem maxCollisionClassCard_one_le {K n m : ℕ} [NeZero m]
    {u : Fin K → Fin n → ZMod m} (hinj : Function.Injective u) :
    maxCollisionClassCard u 1 ≤ 1 := by
  rw [maxCollisionClassCard_le_iff]
  intro w
  refine Finset.card_le_one.mpr fun A₁ hA₁ A₂ hA₂ ↦ ?_
  rcases mem_collisionClass_iff.mp hA₁ with ⟨hc₁, hs₁⟩
  rcases mem_collisionClass_iff.mp hA₂ with ⟨hc₂, hs₂⟩
  rcases Finset.card_eq_one.mp hc₁ with ⟨i₁, rfl⟩
  rcases Finset.card_eq_one.mp hc₂ with ⟨i₂, rfl⟩
  rw [subsetSum_singleton] at hs₁ hs₂
  have hi : i₁ = i₂ := hinj (hs₁.trans hs₂.symm)
  rw [hi]

/-- When $K \ge 1$ and $u$ is injective, $F_1 = 1$ (`main.tex` line 181). -/
theorem maxCollisionClassCard_one_eq_one {K n m : ℕ} [NeZero m]
    {u : Fin K → Fin n → ZMod m} (hK : 1 ≤ K) (hinj : Function.Injective u) :
    maxCollisionClassCard u 1 = 1 := by
  refine le_antisymm (maxCollisionClassCard_one_le hinj) ?_
  let i₀ : Fin K := ⟨0, hK⟩
  have hmem : ({i₀} : Finset (Fin K)) ∈ collisionClass u 1 (u i₀) := by
    rw [mem_collisionClass_iff]
    exact ⟨Finset.card_singleton i₀, subsetSum_singleton u i₀⟩
  have hpos : 1 ≤ (collisionClass u 1 (u i₀)).card :=
    Finset.card_pos.mpr ⟨{i₀}, hmem⟩
  exact hpos.trans (card_collisionClass_le_maxCollisionClassCard u 1 (u i₀))

/-- Removing a fixed element $i \in T$ maps $\{T \in C_w^{(s)} : i \in T\}$ injectively into
$C_{w - u_i}^{(s-1)}$, so $|\{T \in C_w^{(s)} : i \in T\}| \le |C_{w - u_i}^{(s-1)}| \le F_{s-1}$
(`main.tex` lines 168–172). -/
theorem card_filter_mem_collisionClass_le {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) {s : ℕ} (w : Fin n → ZMod m) (i : Fin K) :
    ((collisionClass u s w).filter fun T ↦ i ∈ T).card ≤
      maxCollisionClassCard u (s - 1) := by
  classical
  have hle : ((collisionClass u s w).filter fun T ↦ i ∈ T).card ≤
      (collisionClass u (s - 1) (w - u i)).card := by
    refine Finset.card_le_card_of_injOn (fun T ↦ T.erase i) ?_ ?_
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter, mem_collisionClass_iff] at hT
      rcases hT with ⟨⟨hcard, hsum⟩, hiT⟩
      rw [Finset.mem_coe, mem_collisionClass_iff]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_erase_of_mem hiT, hcard]
      · have hadd := subsetSum_erase_add u hiT
        rw [hsum] at hadd
        exact eq_sub_of_add_eq hadd
    · intro T₁ hT₁ T₂ hT₂ heq
      dsimp at heq
      rw [Finset.mem_coe, Finset.mem_filter] at hT₁ hT₂
      rw [← Finset.insert_erase hT₁.2, heq, Finset.insert_erase hT₂.2]
  exact hle.trans (card_collisionClass_le_maxCollisionClassCard u (s - 1) (w - u i))

/-- **Maximal moonflower greedy intersection step (`main.tex` lines 160–172)**: Fix $s \ge 1$ and
$w \in \mathbb{Z}_m^n$. If every moonflower in $C_w^{(s)}$ has size at most $M_s$, then choosing a
largest moonflower $\mathcal{F} \subseteq C_w^{(s)}$ and setting $W = \bigcup_{S \in \mathcal{F}} S$
forces every $T \in C_w^{(s)}$ to intersect $W$, yielding
$$|C_w^{(s)}| \le s \cdot M_s \cdot F_{s-1}.$$ -/
theorem card_collisionClass_le_mul_of_moonflower_bound {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) {s M_s : ℕ} (hs : 1 ≤ s) (w : Fin n → ZMod m)
    (hmf_bound : ∀ (L : ℕ) (A : Fin L → Finset (Fin K)),
      (∀ h : Fin L, A h ∈ collisionClass u s w) → IsMoonflower A → L ≤ M_s) :
    (collisionClass u s w).card ≤ s * M_s * maxCollisionClassCard u (s - 1) := by
  classical
  let mfFamily : Finset (Finset (Finset (Fin K))) :=
    (collisionClass u s w).powerset.filter IsMoonflowerFamily
  have hempty_mem : ∅ ∈ mfFamily := by
    simp [mfFamily, Finset.isMoonflowerFamily_empty]
  rcases Finset.exists_max_image mfFamily Finset.card ⟨∅, hempty_mem⟩ with
    ⟨ℱ, hℱ_mem, hℱ_max⟩
  have hℱ_sub : ℱ ⊆ collisionClass u s w :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hℱ_mem).1
  have hℱ_mf : IsMoonflowerFamily ℱ := (Finset.mem_filter.mp hℱ_mem).2
  rcases hℱ_mf.exists_fin_indexing with ⟨A, _, hA_mem, hA_mf⟩
  have hℱ_card_le : ℱ.card ≤ M_s :=
    hmf_bound ℱ.card A (fun h ↦ hℱ_sub (hA_mem h)) hA_mf
  let W : Finset (Fin K) := ℱ.biUnion id
  have hW_card : W.card ≤ s * M_s := by
    calc W.card ≤ ∑ S ∈ ℱ, S.card := Finset.card_biUnion_le
      _ = ∑ _S ∈ ℱ, s := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        exact (mem_collisionClass_iff.mp (hℱ_sub hS)).1
      _ = ℱ.card * s := by simp [Finset.sum_const]
      _ = s * ℱ.card := mul_comm _ _
      _ ≤ s * M_s := Nat.mul_le_mul_left s hℱ_card_le
  -- Every T ∈ C_w^{(s)} intersects W; otherwise ℱ ∪ {T} would be a larger moonflower.
  have hcov : collisionClass u s w ⊆
      W.biUnion (fun i ↦ (collisionClass u s w).filter fun T ↦ i ∈ T) := by
    intro T hT
    rw [Finset.mem_biUnion]
    by_contra hnot
    push Not at hnot
    have hdisj : Disjoint T W := by
      refine Finset.disjoint_left.mpr fun i hiT hiW ↦ ?_
      exact hnot i hiW (Finset.mem_filter.mpr ⟨hT, hiT⟩)
    have hT_card : T.card = s := (mem_collisionClass_iff.mp hT).1
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    rcases hℱ_mf.insert_of_disjoint_biUnion hT_ne hdisj with ⟨hT_notMem, hins_mf⟩
    have hins_sub : insert T ℱ ⊆ collisionClass u s w :=
      Finset.insert_subset_iff.mpr ⟨hT, hℱ_sub⟩
    have hins_mem : insert T ℱ ∈ mfFamily :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, hins_mf⟩
    have hle := hℱ_max (insert T ℱ) hins_mem
    rw [Finset.card_insert_of_notMem hT_notMem] at hle
    omega
  calc (collisionClass u s w).card
      ≤ (W.biUnion (fun i ↦ (collisionClass u s w).filter fun T ↦ i ∈ T)).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ i ∈ W, ((collisionClass u s w).filter fun T ↦ i ∈ T).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ W, maxCollisionClassCard u (s - 1) :=
        Finset.sum_le_sum fun i _ ↦ card_filter_mem_collisionClass_le u w i
    _ = W.card * maxCollisionClassCard u (s - 1) := by simp [Finset.sum_const]
    _ ≤ (s * M_s) * maxCollisionClassCard u (s - 1) :=
        Nat.mul_le_mul_right _ hW_card

/-- **Recurrence $F_s \le s M_s F_{s-1}$ (`main.tex` line 175)**: If every moonflower in every
$s$-sum collision class $C_w^{(s)}$ has size at most $M_s$, then $F_s \le s M_s F_{s-1}$. -/
theorem maxCollisionClassCard_le_mul_of_moonflower_bound {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) {s M_s : ℕ} (hs : 1 ≤ s)
    (hmf_bound : ∀ (w : Fin n → ZMod m) (L : ℕ) (A : Fin L → Finset (Fin K)),
      (∀ h : Fin L, A h ∈ collisionClass u s w) → IsMoonflower A → L ≤ M_s) :
    maxCollisionClassCard u s ≤ s * M_s * maxCollisionClassCard u (s - 1) := by
  rw [maxCollisionClassCard_le_iff]
  intro w
  exact card_collisionClass_le_mul_of_moonflower_bound u hs w (hmf_bound w)

/-- **Recurrence $F_s \le 2 s^2 (n + 1)^s F_{s-1}$ (`main.tex` line 179)**: Under the equal-sum
moonflower bound $L \le s((n + 1)^s + 1)$, we have $M_s \le 2 s (n + 1)^s$ and hence
$F_s \le 2 s^2 (n + 1)^s F_{s-1}$. -/
theorem maxCollisionClassCard_le_two_sq_pow_mul {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) {s : ℕ} (hs : 1 ≤ s)
    (hmf_bound : ∀ (w : Fin n → ZMod m) (L : ℕ) (A : Fin L → Finset (Fin K)),
      (∀ h : Fin L, A h ∈ collisionClass u s w) → IsMoonflower A →
        L ≤ s * ((n + 1) ^ s + 1)) :
    maxCollisionClassCard u s ≤
      (2 * s ^ 2 * (n + 1) ^ s) * maxCollisionClassCard u (s - 1) := by
  have h1 := maxCollisionClassCard_le_mul_of_moonflower_bound u hs hmf_bound
  have hpow_pos : 1 ≤ (n + 1) ^ s := Nat.one_le_pow s (n + 1) (by omega)
  have hfactor : s * (s * ((n + 1) ^ s + 1)) ≤ 2 * s ^ 2 * (n + 1) ^ s := by
    calc s * (s * ((n + 1) ^ s + 1))
        = s ^ 2 * ((n + 1) ^ s + 1) := by ring
      _ ≤ s ^ 2 * ((n + 1) ^ s + (n + 1) ^ s) :=
        Nat.mul_le_mul_left (s ^ 2) (Nat.add_le_add_left hpow_pos _)
      _ = 2 * s ^ 2 * (n + 1) ^ s := by ring
  exact h1.trans (Nat.mul_le_mul_right _ hfactor)

/-! ## Part 2: Product Bound $F_s \le \prod_{d=2}^s 2 d^2 (n + 1)^d \le n^{3 s^2}$ -/

/-- **Product bound $F_s \le \prod_{d=2}^s 2 d^2 (n + 1)^d$ (`main.tex` line 183)**: If $u$ is
injective and satisfies the equal-sum moonflower bound for every $1 \le d \le s$, then
$$F_s \le \prod_{d \in [2, s]} 2 d^2 (n + 1)^d.$$ -/
theorem maxCollisionClassCard_le_prod {K n m : ℕ} [NeZero m]
    {u : Fin K → Fin n → ZMod m} (hinj : Function.Injective u)
    (hmf_bound : ∀ {d : ℕ}, 1 ≤ d → ∀ (w : Fin n → ZMod m) (L : ℕ)
      (A : Fin L → Finset (Fin K)),
      (∀ h : Fin L, A h ∈ collisionClass u d w) → IsMoonflower A →
        L ≤ d * ((n + 1) ^ d + 1)) :
    ∀ {s : ℕ}, 1 ≤ s →
      maxCollisionClassCard u s ≤
        ∏ d ∈ Finset.Icc 2 s, (2 * d ^ 2 * (n + 1) ^ d) := by
  intro s hs
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simpa using maxCollisionClassCard_one_le hinj
    · have hk1 : 1 ≤ k := by omega
      have hstep := maxCollisionClassCard_le_two_sq_pow_mul u (by omega : 1 ≤ k + 1)
        (hmf_bound (by omega))
      simp only [Nat.add_sub_cancel] at hstep
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem : k + 1 ∉ Finset.Icc 2 k := by
        simp [Finset.mem_Icc]
      rw [hIcc, Finset.prod_insert hnotMem]
      exact hstep.trans (Nat.mul_le_mul_left _ (ih hk1))

/-- For every $d \ge 2$ and $n \ge 4$, $2 d^2 (n + 1)^d \le n^{6 d - 3}$. -/
private theorem two_mul_sq_mul_add_one_pow_le {n d : ℕ} (hn : 4 ≤ n) (hd : 2 ≤ d) :
    2 * d ^ 2 * (n + 1) ^ d ≤ n ^ (6 * d - 3) := by
  have h2_le_n : 2 ≤ n := by omega
  have hd_le_pow : d ≤ n ^ d := le_of_lt (Nat.lt_pow_self (by omega : 1 < n))
  have hd2_le : d ^ 2 ≤ n ^ (2 * d) := by
    calc d ^ 2 = d * d := sq d
      _ ≤ n ^ d * n ^ d := Nat.mul_le_mul hd_le_pow hd_le_pow
      _ = n ^ (2 * d) := by rw [← pow_add, two_mul]
  have hn1_le : n + 1 ≤ n ^ 2 := by
    calc n + 1 ≤ 4 * n := by omega
      _ ≤ n * n := Nat.mul_le_mul_right n hn
      _ = n ^ 2 := (sq n).symm
  have hpow_le : (n + 1) ^ d ≤ n ^ (2 * d) := by
    calc (n + 1) ^ d ≤ (n ^ 2) ^ d := Nat.pow_le_pow_left hn1_le d
      _ = n ^ (2 * d) := (pow_mul n 2 d).symm
  have hprod_le : 2 * d ^ 2 * (n + 1) ^ d ≤ n ^ (4 * d + 1) := by
    calc 2 * d ^ 2 * (n + 1) ^ d
        ≤ n * n ^ (2 * d) * n ^ (2 * d) :=
          Nat.mul_le_mul (Nat.mul_le_mul h2_le_n hd2_le) hpow_le
      _ = n ^ 1 * n ^ (2 * d) * n ^ (2 * d) := by rw [pow_one]
      _ = n ^ (4 * d + 1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  exact hprod_le.trans (Nat.pow_le_pow_right (by omega : 0 < n) (by omega))

/-- **Collision-class polynomial bound $F_s \le n^{3 s^2}$ (`main.tex` lines 159, 183–186)**:
For $s \ge 1$ and $n \ge 4$, if $u$ is injective and satisfies the equal-sum moonflower bound,
then $F_s \le n^{3 s^2}$. -/
theorem maxCollisionClassCard_le_pow {K n m : ℕ} [NeZero m]
    {u : Fin K → Fin n → ZMod m} (hinj : Function.Injective u)
    (hmf_bound : ∀ {d : ℕ}, 1 ≤ d → ∀ (w : Fin n → ZMod m) (L : ℕ)
      (A : Fin L → Finset (Fin K)),
      (∀ h : Fin L, A h ∈ collisionClass u d w) → IsMoonflower A →
        L ≤ d * ((n + 1) ^ d + 1))
    {s : ℕ} (hs : 1 ≤ s) (hn : 4 ≤ n) :
    maxCollisionClassCard u s ≤ n ^ (3 * s ^ 2) := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      calc maxCollisionClassCard u 1 ≤ 1 := maxCollisionClassCard_one_le hinj
        _ ≤ n ^ (3 * 1 ^ 2) := Nat.one_le_pow _ n (by omega)
    · have hk1 : 1 ≤ k := by omega
      have hstep := maxCollisionClassCard_le_two_sq_pow_mul u (by omega : 1 ≤ k + 1)
        (hmf_bound (by omega))
      simp only [Nat.add_sub_cancel] at hstep
      have hfac := two_mul_sq_mul_add_one_pow_le hn (by omega : 2 ≤ k + 1)
      have hexp : (6 * (k + 1) - 3) + 3 * k ^ 2 = 3 * (k + 1) ^ 2 := by
        have : 6 * (k + 1) ≥ 3 := by omega
        zify [this]
        ring
      calc maxCollisionClassCard u (k + 1)
          ≤ (2 * (k + 1) ^ 2 * (n + 1) ^ (k + 1)) * maxCollisionClassCard u k := hstep
        _ ≤ n ^ (6 * (k + 1) - 3) * n ^ (3 * k ^ 2) := Nat.mul_le_mul hfac (ih hk1)
        _ = n ^ ((6 * (k + 1) - 3) + 3 * k ^ 2) := (pow_add n _ _).symm
        _ = n ^ (3 * (k + 1) ^ 2) := by rw [hexp]

/-- **Partition binomial inequality (`main.tex` lines 187–195)**:
$$\binom{K}{s} = \sum_{w \in \mathbb{Z}_m^n} |C_w^{(s)}| \le m^n F_s.$$ -/
theorem choose_le_pow_mul_maxCollisionClassCard {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) (s : ℕ) :
    K.choose s ≤ m ^ n * maxCollisionClassCard u s := by
  rw [← sum_card_collisionClass_eq_choose u s]
  calc (∑ w : Fin n → ZMod m, (collisionClass u s w).card)
      ≤ ∑ _w : Fin n → ZMod m, maxCollisionClassCard u s :=
        Finset.sum_le_sum fun w _ ↦ card_collisionClass_le_maxCollisionClassCard u s w
    _ = m ^ n * maxCollisionClassCard u s := by
      simp [Finset.sum_const, Fintype.card_pi, ZMod.card]

/-- **Binomial upper bound $\binom{K}{s} \le m^n n^{3 s^2}$ (`main.tex` lines 189–196)** for any
typical $3$-restricted MVF when $s \ge 1$ and $n \ge 4$. -/
theorem choose_le_pow_mul_pow_three_sq {K n m : ℕ}
    {u v : Fin K → Fin n → ZMod m} (hTyp : IsTypicalThreeRestrictedMVF u v)
    {s : ℕ} (hs : 1 ≤ s) (hn : 4 ≤ n) :
    K.choose s ≤ m ^ n * n ^ (3 * s ^ 2) := by
  have : NeZero m := hTyp.neZero_m
  have hinj : Function.Injective u := hTyp.injective_left
  calc K.choose s ≤ m ^ n * maxCollisionClassCard u s :=
        choose_le_pow_mul_maxCollisionClassCard u s
    _ ≤ m ^ n * n ^ (3 * s ^ 2) :=
        Nat.mul_le_mul_left (m ^ n)
          (maxCollisionClassCard_le_pow hinj
            (fun hd w L A hA hmf ↦ equal_sum_moonflower_bound hTyp w hd A hA hmf) hs hn)

end

end Papers.arxiv_2608_27859
