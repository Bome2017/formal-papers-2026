module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Chapman, Ilan Levin, "Central Products
   of Cayley-Dickson Loops", arXiv:2603.20495, https://arxiv.org/abs/2603.20495v3, DOI:
   https://doi.org/10.46298/jonas.17802. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2603_20495.Diassociativity

/-!
# Commutants, Rank Recurrence, and Commutativity Degree of Central Products

This module formalizes Section 3 (Proposition 3.1, Theorem 3.2, Equation `(♣)`, Corollary 3.3,
Corollary 3.4, and Remark 3.5) of Adam Chapman and Ilan Levin,
*"Central Products of Cayley-Dickson Loops"*
(`arXiv:2603.20495v3`, *Journal of Non-Associative Structures* 1(1), 2026, `jonas18583.tex`):

1. **Commutator parity in central products (`§3, L58`)**:
   - Using `idxAnticomm` and `loopMulCoeff_comm_sign` from `Diassociativity`, in the central
     product `A = D_1 ∗ ⋯ ∗ D_m`, `[x, y] = (-1)^{anticommCount x.idx y.idx} ∈ {±1}`
     (`loopCommutator_eq_centerEmbed_pow`, `loopCommutator_eq_one_or_negOne`), so `x * y = y * x`
     (when `char(F) ≠ 2`) if and only if `Even (anticommCount x.idx y.idx)`.
2. **Proposition 3.1 (`card_commutantQuot_of_mem_factorSet_sdiff_centerSet`, `§3, L64–66`)**:
   - For `x ∈ D_k \ Z`, `|C_A(x) / Z| = 2^{(m-1)n + 1} = (1 / 2^{n-1}) · 2^{mn} =
     (1 / 2^{n-1}) · |A / Z|`.
3. **Theorem 3.2 (`card_commutantQuot_div_eq_of_rank`, `§3, L80–82`)**:
   - For `y ∈ A` with `rank_A(y) = k`, `|C_A(y) / Z| / 2^{mn} = 1/2 + 1/2 · (2p - 1)^k` where
     `p = 1 / 2^{n-1}`.
4. **Equation `(♣)` (`card_rank_eq`, `§3, L103–106`)**:
   - When `|Z| < ∞`, `#{x ∈ A | rank_A(x) = k} = |Z| · m.choose k · (2^n - 1)^k`.
5. **Corollary 3.3 (`commutativityDegree_centralProduct_two`, `§3, L108–110`), Corollary 3.4
   (`isDiassociativeLoop_KLoop`, `not_isCommutative_KLoop`,
   `tendsto_commutativityDegree_KLoop_one`,
   `exists_noncommutative_loop_seq_tendsto_commutativityDegree_one`; `Abstract L12`,
   `§3, L129–135`), and Remark 3.5 (`commutativityDegree_centralProduct_eq`,
   `tendsto_commutativityDegree_centralProduct_atTop`; `§3, L139–141`)**.
-/

public section

namespace Papers.arxiv_2603_20495

/-! ### 1. Commutator parity and commutants in central products (§3, L58) -/

namespace CentralProduct

variable {F : Type*} [Field F] {m n : ℕ} {Z : Subgroup Fˣ} {hneg : (-1 : Fˣ) ∈ Z}
  {γ : Fin m → Fin n → Z}

/-- Number of coordinates in `S ⊆ Fin m` at which index tuples `u, v : QuotZ m n` anti-commute. -/
def anticommCountOn (S : Finset (Fin m)) (u v : QuotZ m n) : ℕ :=
  (S.filter fun r : Fin m ↦ idxAnticomm (u r) (v r) = true).card

/-- Total number of coordinates `r : Fin m` at which `u, v : QuotZ m n` anti-commute. -/
def anticommCount (u v : QuotZ m n) : ℕ :=
  anticommCountOn Finset.univ u v

theorem anticommCount_def (u v : QuotZ m n) :
    anticommCount u v =
      (Finset.univ.filter fun r : Fin m ↦ idxAnticomm (u r) (v r) = true).card := by
  rfl

theorem anticommCount_eq_anticommCountOn_support (y : CentralProduct F m n Z hneg γ)
    (v : QuotZ m n) :
    anticommCount y.idx v = anticommCountOn (support y) y.idx v := by
  dsimp [anticommCount, anticommCountOn]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_support_iff,
    idxAnticomm_eq_true_iff]
  tauto

/-- Product coefficient commutation rule:
`prodMulCoeff u v = (-1)^{anticommCount u v} · prodMulCoeff v u`. -/
theorem prodMulCoeff_comm_sign (u v : QuotZ m n) :
    prodMulCoeff hneg γ u v =
      (⟨-1, hneg⟩ : Z) ^ anticommCount u v * prodMulCoeff hneg γ v u := by
  rw [prodMulCoeff_def, prodMulCoeff_def]
  have hcongr :
      (∏ r : Fin m, loopMulCoeff hneg (γ r) (u r).val (v r).val) =
        ∏ r : Fin m, (if idxAnticomm (u r) (v r) then (⟨-1, hneg⟩ : Z) else 1) *
          loopMulCoeff hneg (γ r) (v r).val (u r).val :=
    Finset.prod_congr rfl fun r _ ↦ loopMulCoeff_comm_sign (γ r) (u r) (v r)
  rw [hcongr, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

/-- In `CentralProduct F m n Z hneg γ`, `x * y = centerEmbed ((-1)^{anticommCount x.idx y.idx}) *
(y * x)`. -/
theorem mul_eq_centerEmbed_sign_mul_comm (x y : CentralProduct F m n Z hneg γ) :
    x * y =
      centerEmbed ((⟨-1, hneg⟩ : Z) ^ anticommCount x.idx y.idx) * (y * x) := by
  apply ext
  · simp only [mul_coeff, centerEmbed_coeff, centerEmbed_idx, prodMulCoeff_zero_left,
      mul_one, prodMulCoeff_comm_sign x.idx y.idx]
    ac_rfl
  · rw [mul_idx, mul_idx, mul_idx, centerEmbed_idx, xorIdx_zero_left, xorIdx_comm]

/-- Explicit formula for the loop commutator `[x, y]` in `CentralProduct F m n Z hneg γ`:
`[x, y] = centerEmbed ((-1)^{anticommCount x.idx y.idx})`
(`jonas18583.tex`, §3, L58). -/
theorem loopCommutator_eq_centerEmbed_pow (x y : CentralProduct F m n Z hneg γ) :
    loopCommutator x y =
      centerEmbed ((⟨-1, hneg⟩ : Z) ^ anticommCount x.idx y.idx) := by
  rw [loopCommutator_eq_iff]
  exact mul_eq_centerEmbed_sign_mul_comm x y

/-- All commutators `[x, y]` in `CentralProduct F m n Z hneg γ` lie in `{±1}`
(`jonas18583.tex`, §3, L58). -/
theorem loopCommutator_eq_one_or_negOne (x y : CentralProduct F m n Z hneg γ) :
    loopCommutator x y = 1 ∨ loopCommutator x y = negOne := by
  rw [loopCommutator_eq_centerEmbed_pow]
  rcases Nat.even_or_odd (anticommCount x.idx y.idx) with he | ho
  · refine Or.inl ?_
    have h1 : (⟨-1, hneg⟩ : Z) ^ anticommCount x.idx y.idx = 1 := by
      apply Subtype.ext
      apply Units.ext
      push_cast
      exact Even.neg_one_pow he
    rw [h1, map_one]
  · refine Or.inr ?_
    have hneg1 : (⟨-1, hneg⟩ : Z) ^ anticommCount x.idx y.idx = ⟨-1, hneg⟩ := by
      apply Subtype.ext
      apply Units.ext
      push_cast
      exact Odd.neg_one_pow ho
    rw [hneg1]
    apply ext <;> simp

theorem mul_comm_iff_prodMulCoeff_eq (a b : CentralProduct F m n Z hneg γ) :
    a * b = b * a ↔ prodMulCoeff hneg γ a.idx b.idx = prodMulCoeff hneg γ b.idx a.idx := by
  constructor
  · intro h
    have hc := congrArg coeff h
    simp only [mul_coeff] at hc
    rw [mul_comm b.coeff a.coeff] at hc
    exact mul_left_cancel hc
  · intro h
    apply ext
    · simp only [mul_coeff, h, mul_comm a.coeff b.coeff]
    · simp only [mul_idx, xorIdx_comm]

private lemma neg_one_pow_eq_one_iff_even (h2 : (2 : F) ≠ 0) (k : ℕ) :
    ((⟨-1, hneg⟩ : Z) ^ k = 1) ↔ Even k := by
  constructor
  · intro hk
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hF : (-1 : F) ^ k = 1 := by
      have := congrArg (fun z : Z ↦ ((z : Fˣ) : F)) hk
      simpa using this
    rw [Odd.neg_one_pow hodd] at hF
    apply h2
    have hsum : (-1 : F) + 1 = 1 + 1 := congrArg (fun a : F ↦ a + 1) hF
    rw [neg_add_cancel, one_add_one_eq_two] at hsum
    exact hsum.symm
  · intro heven
    apply Subtype.ext
    apply Units.ext
    push_cast
    exact Even.neg_one_pow heven

/-- Over a field `F` of characteristic `≠ 2`, two elements `x, y ∈ D_1 ∗ ⋯ ∗ D_m` commute if and
only if the number of coordinates where `x.idx` and `y.idx` anti-commute is even
(`jonas18583.tex`, §3, L58). -/
theorem mul_comm_iff_even_anticommCount (h2 : (2 : F) ≠ 0)
    (x y : CentralProduct F m n Z hneg γ) :
    x * y = y * x ↔ Even (anticommCount x.idx y.idx) := by
  rw [← loopCommutator_eq_one_iff, loopCommutator_eq_centerEmbed_pow,
    ← MonoidHom.map_one centerEmbed, centerEmbed_injective.eq_iff,
    neg_one_pow_eq_one_iff_even h2]

/-- The quotient commutant `C_A(y) / Z ⊆ A / Z` consisting of cosets `v : QuotZ m n` whose
representatives commute with `y` (`jonas18583.tex`, §3, L58, L64–66, L80–82). -/
noncomputable def commutantQuot (y : CentralProduct F m n Z hneg γ) : Finset (QuotZ m n) :=
  let _ : DecidablePred (fun v : QuotZ m n ↦
    (⟨1, v⟩ : CentralProduct F m n Z hneg γ) ∈
      commutant (CentralProduct F m n Z hneg γ) y) := Classical.decPred _
  Finset.univ.filter fun v : QuotZ m n ↦
    (⟨1, v⟩ : CentralProduct F m n Z hneg γ) ∈ commutant (CentralProduct F m n Z hneg γ) y

theorem mem_commutantQuot_iff {y : CentralProduct F m n Z hneg γ} {v : QuotZ m n} :
    v ∈ commutantQuot y ↔
      y * (⟨1, v⟩ : CentralProduct F m n Z hneg γ) = ⟨1, v⟩ * y := by
  simp [commutantQuot]

theorem mem_commutant_iff_toQuotZ_mem_commutantQuot
    {y x : CentralProduct F m n Z hneg γ} :
    x ∈ commutant (CentralProduct F m n Z hneg γ) y ↔ x.toQuotZ ∈ commutantQuot y := by
  rw [mem_commutant_iff, mem_commutantQuot_iff, toQuotZ_apply,
    mul_comm_iff_prodMulCoeff_eq, mul_comm_iff_prodMulCoeff_eq]

theorem mem_commutantQuot_iff_even_anticommCount (h2 : (2 : F) ≠ 0)
    (y : CentralProduct F m n Z hneg γ) (v : QuotZ m n) :
    v ∈ commutantQuot y ↔ Even (anticommCount y.idx v) := by
  rw [mem_commutantQuot_iff, mul_comm_iff_even_anticommCount h2]

/-! ### 2. Proposition 3.1 and Theorem 3.2 (Rank Recurrence) -/

/-- Auxiliary set of index tuples `v : QuotZ m n` having even anticommCount with `u` on `S`. -/
def evenAnticommFinset (S : Finset (Fin m)) (u : QuotZ m n) : Finset (QuotZ m n) :=
  Finset.univ.filter fun v : QuotZ m n ↦ Even (anticommCountOn S u v)

theorem mem_evenAnticommFinset_iff {S : Finset (Fin m)} {u v : QuotZ m n} :
    v ∈ evenAnticommFinset S u ↔ Even (anticommCountOn S u v) := by
  simp [evenAnticommFinset]

theorem commutantQuot_eq_evenAnticommFinset (h2 : (2 : F) ≠ 0)
    (y : CentralProduct F m n Z hneg γ) :
    commutantQuot y = evenAnticommFinset (support y) y.idx := by
  ext v
  rw [mem_commutantQuot_iff_even_anticommCount h2, anticommCount_eq_anticommCountOn_support,
    mem_evenAnticommFinset_iff]

private def swapAtCoord (k₀ : Fin m) :
    Fin (2 ^ n) × QuotZ m n ≃ Fin (2 ^ n) × QuotZ m n where
  toFun p := (p.2 k₀, Function.update p.2 k₀ p.1)
  invFun p := (p.2 k₀, Function.update p.2 k₀ p.1)
  left_inv := fun ⟨w, v⟩ ↦ by
    ext
    · simp
    · simp
  right_inv := fun ⟨w, v⟩ ↦ by
    ext
    · simp
    · simp

private lemma sum_update_coord (k₀ : Fin m) (f : QuotZ m n → ℕ) :
    (∑ v : QuotZ m n, ∑ w : Fin (2 ^ n), f (Function.update v k₀ w)) =
      2 ^ n * ∑ v : QuotZ m n, f v := by
  have h1 : (∑ v : QuotZ m n, ∑ w : Fin (2 ^ n), f (Function.update v k₀ w)) =
      ∑ p : Fin (2 ^ n) × QuotZ m n, f ((swapAtCoord k₀ p).2) := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    rfl
  rw [h1, Equiv.sum_comp (swapAtCoord k₀) (fun p : Fin (2 ^ n) × QuotZ m n ↦ f p.2),
    Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ]

private lemma anticommCountOn_update_of_notMem {S : Finset (Fin m)} {k₀ : Fin m}
    (hk₀ : k₀ ∉ S) (u v : QuotZ m n) (w : Fin (2 ^ n)) :
    anticommCountOn S u (Function.update v k₀ w) = anticommCountOn S u v := by
  dsimp [anticommCountOn]
  congr 1
  refine Finset.filter_congr fun r hr ↦ ?_
  have hrk : r ≠ k₀ := fun h ↦ hk₀ (h ▸ hr)
  simp [hrk]

private lemma anticommCountOn_insert {S : Finset (Fin m)} {k₀ : Fin m}
    (hk₀ : k₀ ∉ S) (u v : QuotZ m n) :
    anticommCountOn (insert k₀ S) u v =
      (if idxAnticomm (u k₀) (v k₀) then 1 else 0) + anticommCountOn S u v := by
  dsimp [anticommCountOn]
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hk₀]), add_comm]
  · simp

private lemma card_idxAnticomm_false {u₀ : Fin (2 ^ n)} (hu₀ : u₀ ≠ 0) :
    (Finset.univ.filter fun w : Fin (2 ^ n) ↦ idxAnticomm u₀ w = false).card = 2 := by
  have hset : (Finset.univ.filter fun w : Fin (2 ^ n) ↦ idxAnticomm u₀ w = false) =
      {0, u₀} := by
    ext w
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, idxAnticomm_eq_false_iff]
    simp [hu₀, eq_comm]
  rw [hset, Finset.card_pair hu₀.symm]

private lemma card_idxAnticomm_true {u₀ : Fin (2 ^ n)} (hu₀ : u₀ ≠ 0) :
    (Finset.univ.filter fun w : Fin (2 ^ n) ↦ idxAnticomm u₀ w = true).card = 2 ^ n - 2 := by
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 ^ n))))
    (p := fun w : Fin (2 ^ n) ↦ idxAnticomm u₀ w = true)
  have hnot : (Finset.univ.filter fun w : Fin (2 ^ n) ↦ ¬ idxAnticomm u₀ w = true) =
      (Finset.univ.filter fun w : Fin (2 ^ n) ↦ idxAnticomm u₀ w = false) :=
    Finset.filter_congr fun w _ ↦ by cases idxAnticomm u₀ w <;> simp
  rw [hnot, card_idxAnticomm_false hu₀, Finset.card_univ, Fintype.card_fin] at hcomp
  omega

private lemma two_pow_mul_card_evenAnticommFinset_insert {S : Finset (Fin m)} {k₀ : Fin m}
    (hk₀ : k₀ ∉ S) {u : QuotZ m n} (hu₀ : u k₀ ≠ 0) :
    2 ^ n * (evenAnticommFinset (insert k₀ S) u).card =
      2 * (evenAnticommFinset S u).card +
        (2 ^ n - 2) * (2 ^ (m * n) - (evenAnticommFinset S u).card) := by
  let f : QuotZ m n → ℕ := fun v ↦ if v ∈ evenAnticommFinset (insert k₀ S) u then 1 else 0
  have hsum_f : (∑ v : QuotZ m n, f v) = (evenAnticommFinset (insert k₀ S) u).card := by
    simp [f]
  have htotal := sum_update_coord k₀ f
  rw [hsum_f] at htotal
  rw [← htotal]
  have hinner : ∀ v : QuotZ m n,
      (∑ w : Fin (2 ^ n), f (Function.update v k₀ w)) =
        if v ∈ evenAnticommFinset S u then 2 else 2 ^ n - 2 := by
    intro v
    by_cases hv : v ∈ evenAnticommFinset S u
    · simp only [hv, ↓reduceIte]
      have hev : Even (anticommCountOn S u v) := mem_evenAnticommFinset_iff.mp hv
      have hcongr : (∑ w : Fin (2 ^ n), f (Function.update v k₀ w)) =
          (Finset.univ.filter fun w : Fin (2 ^ n) ↦ idxAnticomm (u k₀) w = false).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hmem_iff : Function.update v k₀ w ∈ evenAnticommFinset (insert k₀ S) u ↔
            idxAnticomm (u k₀) w = false := by
          rw [mem_evenAnticommFinset_iff, anticommCountOn_insert hk₀, Function.update_self,
            anticommCountOn_update_of_notMem hk₀]
          cases hanti : idxAnticomm (u k₀) w
          · simp [hev]
          · have hnot : ¬ Even (1 + anticommCountOn S u v) := by
              intro h1
              rw [add_comm, Nat.even_add_one] at h1
              exact h1 hev
            simp [hnot]
        dsimp only [f]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hmem_iff.mp h1) h2
        · exact absurd (hmem_iff.mpr h2) h1
        · rfl
      rw [hcongr, card_idxAnticomm_false hu₀]
    · simp only [hv, ↓reduceIte]
      have hnev : ¬ Even (anticommCountOn S u v) :=
        fun h ↦ hv (mem_evenAnticommFinset_iff.mpr h)
      have hcongr : (∑ w : Fin (2 ^ n), f (Function.update v k₀ w)) =
          (Finset.univ.filter fun w : Fin (2 ^ n) ↦ idxAnticomm (u k₀) w = true).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hmem_iff : Function.update v k₀ w ∈ evenAnticommFinset (insert k₀ S) u ↔
            idxAnticomm (u k₀) w = true := by
          rw [mem_evenAnticommFinset_iff, anticommCountOn_insert hk₀, Function.update_self,
            anticommCountOn_update_of_notMem hk₀]
          cases hanti : idxAnticomm (u k₀) w
          · simp [hnev]
          · have hev1 : Even (1 + anticommCountOn S u v) := by
              rw [add_comm, Nat.even_add_one]
              exact hnev
            simp [hev1]
        dsimp only [f]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hmem_iff.mp h1) h2
        · exact absurd (hmem_iff.mpr h2) h1
        · rfl
      rw [hcongr, card_idxAnticomm_true hu₀]
  have hsum_split :
      (∑ v : QuotZ m n, ∑ w : Fin (2 ^ n), f (Function.update v k₀ w)) =
        ∑ v : QuotZ m n, if v ∈ evenAnticommFinset S u then 2 else 2 ^ n - 2 :=
    Finset.sum_congr rfl fun v _ ↦ hinner v
  rw [hsum_split, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm _ 2,
    mul_comm _ (2 ^ n - 2)]
  congr 2
  have hcompl : (Finset.univ.filter fun x : QuotZ m n ↦ x ∉ evenAnticommFinset S u).card +
      (evenAnticommFinset S u).card = Fintype.card (QuotZ m n) := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (QuotZ m n)))
      (p := fun x : QuotZ m n ↦ x ∉ evenAnticommFinset S u)
    have h2 : (Finset.univ.filter fun x : QuotZ m n ↦ ¬ x ∉ evenAnticommFinset S u) =
        evenAnticommFinset S u := by
      ext x
      simp
    rw [h2, Finset.card_univ] at h1
    exact h1
  rw [card_quotZ] at hcompl
  omega

/-- **Proposition 3.1** (`jonas18583.tex`, §3, L64–66):
Let `D_1, …, D_m` be `n`-fold Cayley–Dickson loops over `Z` and let `x ∈ D_k \ Z` for some
`k ∈ {1, …, m}`. Then `C_A(x) / Z` has cardinality `2^{(m - 1)n + 1} = (1 / 2^{n - 1}) · 2^{mn} =
(1 / 2^{n - 1}) · |A / Z|`. -/
theorem card_commutantQuot_of_mem_factorSet_sdiff_centerSet (h2 : (2 : F) ≠ 0) (k : Fin m)
    {x : CentralProduct F m n Z hneg γ} (hx : x ∈ factorSet k \ centerSet) :
    (commutantQuot x).card = 2 ^ ((m - 1) * n + 1) ∧
      ((commutantQuot x).card : ℚ) = (1 / (2 : ℚ) ^ (n - 1)) * (2 : ℚ) ^ (m * n) ∧
      ((commutantQuot x).card : ℚ) =
        (1 / (2 : ℚ) ^ (n - 1)) * (Fintype.card (QuotZ m n) : ℚ) := by
  have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)
  rcases (mem_factorSet_sdiff_centerSet_iff k).mp hx with ⟨hxk, hother⟩
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hlt1 : (x.idx k).val < 1 := by
      have := (x.idx k).isLt
      simpa [hn0] using this
    have h0val : (0 : Fin (2 ^ n)).val = 0 := rfl
    exact hxk (Fin.ext (by omega))
  have hsupp : support x = {k} := by
    ext r
    rw [mem_support_iff, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hrk
      exact hne (hother r hrk)
    · rintro rfl
      exact hxk
  have hempty : (evenAnticommFinset ∅ x.idx).card = 2 ^ (m * n) := by
    have huniv : evenAnticommFinset (∅ : Finset (Fin m)) x.idx = Finset.univ := by
      ext v
      simp [evenAnticommFinset, anticommCountOn]
    rw [huniv, Finset.card_univ, card_quotZ]
  have hrec := two_pow_mul_card_evenAnticommFinset_insert
    (S := (∅ : Finset (Fin m))) (k₀ := k) (Finset.notMem_empty k) hxk
  rw [hempty, Nat.sub_self, mul_zero, add_zero] at hrec
  have hcard_eq : (commutantQuot x).card = 2 ^ ((m - 1) * n + 1) := by
    rw [commutantQuot_eq_evenAnticommFinset h2, hsupp]
    have hpow : 2 ^ n * 2 ^ ((m - 1) * n + 1) = 2 * 2 ^ (m * n) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      calc
        n + ((m - 1) * n + 1) = (m - 1 + 1) * n + 1 := by ring
        _ = m * n + 1 := by rw [Nat.sub_add_cancel hm_pos]
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos n) (hrec.trans hpow.symm)
  have hrat1 : ((commutantQuot x).card : ℚ) =
      (1 / (2 : ℚ) ^ (n - 1)) * (2 : ℚ) ^ (m * n) := by
    rw [hcard_eq]
    have hpow_eq : (2 : ℚ) ^ (n - 1) * (2 : ℚ) ^ ((m - 1) * n + 1) = (2 : ℚ) ^ (m * n) := by
      rw [← pow_add]
      congr 1
      calc
        (n - 1) + ((m - 1) * n + 1) = (n - 1 + 1) + (m - 1) * n := by ring
        _ = n + (m - 1) * n := by rw [Nat.sub_add_cancel hn_pos]
        _ = (1 + (m - 1)) * n := by ring
        _ = m * n := by rw [Nat.add_sub_of_le hm_pos]
    push_cast
    rw [← hpow_eq]
    field_simp
  refine ⟨hcard_eq, hrat1, ?_⟩
  rw [hrat1, card_quotZ, Nat.cast_pow, Nat.cast_ofNat]

private lemma card_evenAnticommFinset_div_eq (S : Finset (Fin m)) (u : QuotZ m n)
    (hS : ∀ r ∈ S, u r ≠ 0) :
    ((evenAnticommFinset S u).card : ℚ) / (2 : ℚ) ^ (m * n) =
      1 / 2 + 1 / 2 * (2 * (1 / (2 : ℚ) ^ (n - 1)) - 1) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have huniv : evenAnticommFinset (∅ : Finset (Fin m)) u = Finset.univ := by
      ext v
      simp [evenAnticommFinset, anticommCountOn]
    rw [huniv, Finset.card_univ, card_quotZ, Finset.card_empty, pow_zero, mul_one,
      Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    norm_num
  | @insert k₀ S hk₀ ih =>
    have hu₀ : u k₀ ≠ 0 := hS k₀ (Finset.mem_insert_self k₀ S)
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have hlt1 : (u k₀).val < 1 := by
        have := (u k₀).isLt
        simpa [hn0] using this
      have h0val : (0 : Fin (2 ^ n)).val = 0 := rfl
      exact hu₀ (Fin.ext (by omega))
    have h2n_ge : 2 ≤ 2 ^ n := by
      calc
        2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn_pos
    have hle_card : (evenAnticommFinset S u).card ≤ 2 ^ (m * n) := by
      calc
        (evenAnticommFinset S u).card ≤ Fintype.card (QuotZ m n) :=
          Finset.card_le_univ _
        _ = 2 ^ (m * n) := card_quotZ
    have hrec_nat := two_pow_mul_card_evenAnticommFinset_insert hk₀ hu₀
    have hrec_rat : (2 : ℚ) ^ n * ((evenAnticommFinset (insert k₀ S) u).card : ℚ) =
        2 * ((evenAnticommFinset S u).card : ℚ) +
          ((2 : ℚ) ^ n - 2) * ((2 : ℚ) ^ (m * n) - ((evenAnticommFinset S u).card : ℚ)) := by
      have hcast := congrArg (fun t : ℕ ↦ (t : ℚ)) hrec_nat
      simpa [Nat.cast_sub h2n_ge, Nat.cast_sub hle_card] using hcast
    have ihS := ih (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr))
    have hp : (2 : ℚ) / (2 : ℚ) ^ n = 1 / (2 : ℚ) ^ (n - 1) := by
      have hpow_n : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ']
      rw [hpow_n]
      field_simp
    rw [Finset.card_insert_of_notMem hk₀]
    have h2n_ne : (2 : ℚ) ^ n ≠ 0 := by positivity
    have h2mn_ne : (2 : ℚ) ^ (m * n) ≠ 0 := by positivity
    have hdiv : ((evenAnticommFinset (insert k₀ S) u).card : ℚ) / (2 : ℚ) ^ (m * n) =
        (2 / (2 : ℚ) ^ n) * (((evenAnticommFinset S u).card : ℚ) / (2 : ℚ) ^ (m * n)) +
          (1 - 2 / (2 : ℚ) ^ n) *
            (1 - ((evenAnticommFinset S u).card : ℚ) / (2 : ℚ) ^ (m * n)) := by
      rw [div_eq_iff h2mn_ne]
      apply (mul_left_inj' h2n_ne).mp
      rw [mul_comm _ ((2 : ℚ) ^ n), hrec_rat]
      field_simp
    rw [hdiv, hp, ihS, pow_succ]
    ring

/-- **Theorem 3.2** (`jonas18583.tex`, §3, L80–82):
Let `D_1, …, D_m` be `n`-fold Cayley–Dickson loops over `Z`, `y ∈ A`, and `rank_A(y) = k`.
Then `|C_A(y) / Z| / 2^{mn} = 1/2 + 1/2 · (2p - 1)^k`, where `p = 1 / 2^{n - 1}`. -/
theorem card_commutantQuot_div_eq_of_rank (h2 : (2 : F) ≠ 0)
    (y : CentralProduct F m n Z hneg γ) {k : ℕ} (hk : rank y = k) :
    ((commutantQuot y).card : ℚ) / (2 : ℚ) ^ (m * n) =
      1 / 2 + 1 / 2 * (2 * (1 / (2 : ℚ) ^ (n - 1)) - 1) ^ k := by
  subst hk
  rw [commutantQuot_eq_evenAnticommFinset h2, rank_eq_card_support]
  exact card_evenAnticommFinset_div_eq (support y) y.idx fun r hr ↦ (mem_support_iff.mp hr)

/-! ### 3. Equation `(♣)`: Cardinality of Rank-`k` Elements (§3, L103–106) -/

/-- The finset of index tuples `u : QuotZ m n` with exact support `S ⊆ Fin m`. -/
def quotZWithSupport (S : Finset (Fin m)) : Finset (QuotZ m n) :=
  Fintype.piFinset fun r : Fin m ↦
    if r ∈ S then (Finset.univ.erase (0 : Fin (2 ^ n))) else {(0 : Fin (2 ^ n))}

theorem mem_quotZWithSupport_iff {S : Finset (Fin m)} {u : QuotZ m n} :
    u ∈ quotZWithSupport S ↔ (Finset.univ.filter fun r : Fin m ↦ u r ≠ 0) = S := by
  rw [quotZWithSupport, Fintype.mem_piFinset]
  constructor
  · intro h
    ext r
    rw [Finset.mem_filter]
    have hr := h r
    by_cases hrs : r ∈ S
    · simp only [hrs, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at hr
      simp [hrs, hr]
    · simp only [hrs, ↓reduceIte, Finset.mem_singleton] at hr
      simp [hrs, hr]
  · intro h r
    have hr : r ∈ S ↔ u r ≠ 0 := by
      rw [← h, Finset.mem_filter]
      simp
    by_cases hrs : r ∈ S
    · simp [hrs, hr.mp hrs]
    · have hu0 : u r = 0 := by_contra fun hne ↦ hrs (hr.mpr hne)
      simp [hrs, hu0]

theorem card_quotZWithSupport (S : Finset (Fin m)) :
    (quotZWithSupport (n := n) S).card = (2 ^ n - 1) ^ S.card := by
  rw [quotZWithSupport, Fintype.card_piFinset]
  have hcongr :
      (∏ r : Fin m,
          (if r ∈ S then Finset.univ.erase (0 : Fin (2 ^ n)) else {0}).card) =
        ∏ r : Fin m, if r ∈ S then 2 ^ n - 1 else 1 := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    split_ifs
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · exact Finset.card_singleton 0
  rw [hcongr, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem card_quotZ_support_card_eq (k : ℕ) :
    (Finset.univ.filter fun u : QuotZ m n ↦
      (Finset.univ.filter fun r : Fin m ↦ u r ≠ 0).card = k).card =
      m.choose k * (2 ^ n - 1) ^ k := by
  have hbiUnion :
      (Finset.univ.filter fun u : QuotZ m n ↦
        (Finset.univ.filter fun r : Fin m ↦ u r ≠ 0).card = k) =
        (Finset.powersetCard k (Finset.univ : Finset (Fin m))).biUnion
          (quotZWithSupport (n := n)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, mem_quotZWithSupport_iff]
    constructor
    · intro hk
      exact ⟨Finset.univ.filter fun r ↦ u r ≠ 0, hk, rfl⟩
    · rintro ⟨S, rfl, rfl⟩
      rfl
  rw [hbiUnion, Finset.card_biUnion]
  · have hsum :
        (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
            (quotZWithSupport (n := n) S).card) =
          ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), (2 ^ n - 1) ^ k := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [card_quotZWithSupport, (Finset.mem_powersetCard.mp hS).2]
    rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  · intro S₁ _ S₂ _ hne
    change Disjoint (quotZWithSupport S₁) (quotZWithSupport S₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [mem_quotZWithSupport_iff] at hu₁ hu₂
    exact hne (hu₁.symm.trans hu₂)

/-- **Equation `(♣)`** (`jonas18583.tex`, §3, L103–106):
When `|Z| < ∞`, `#{x ∈ A | rank_A(x) = k} = |Z| · m.choose k · (2^n - 1)^k`. -/
theorem card_rank_eq [Fintype Z] (k : ℕ) :
    (Finset.univ.filter fun x : CentralProduct F m n Z hneg γ ↦ rank x = k).card =
      Fintype.card Z * m.choose k * (2 ^ n - 1) ^ k := by
  have hequiv :
      (Finset.univ.filter fun x : CentralProduct F m n Z hneg γ ↦ rank x = k).card =
        (Finset.univ.filter fun p : Z × QuotZ m n ↦
          (Finset.univ.filter fun r : Fin m ↦ p.2 r ≠ 0).card = k).card := by
    refine Finset.card_bij (fun x _ ↦ equivProd x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [equivProd_apply, ← rank_def]
      exact hx.2
    · intro x₁ _ x₂ _ h
      exact equivProd.injective h
    · intro p hp
      refine ⟨equivProd.symm p, ?_, equivProd.apply_symm_apply p⟩
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [rank_def, equivProd_symm_apply]
      exact hp.2
  rw [hequiv]
  have hprod :
      (Finset.univ.filter fun p : Z × QuotZ m n ↦
        (Finset.univ.filter fun r : Fin m ↦ p.2 r ≠ 0).card = k) =
        (Finset.univ : Finset Z) ×ˢ
          (Finset.univ.filter fun u : QuotZ m n ↦
            (Finset.univ.filter fun r : Fin m ↦ u r ≠ 0).card = k) := by
    ext ⟨z, u⟩
    simp
  rw [hprod, Finset.card_product, Finset.card_univ, card_quotZ_support_card_eq, mul_assoc]

/-! ### 4. Commutativity Degree Formula, Corollary 3.3, Corollary 3.4, and Remark 3.5 -/

private lemma card_commuting_pairs_eq_card_Z_sq_mul_sum [Fintype Z]
    [DecidablePred
      (fun p : CentralProduct F m n Z hneg γ × CentralProduct F m n Z hneg γ ↦
        p.1 * p.2 = p.2 * p.1)] :
    (Finset.univ.filter
      (fun p : CentralProduct F m n Z hneg γ × CentralProduct F m n Z hneg γ ↦
        p.1 * p.2 = p.2 * p.1)).card =
      Fintype.card Z * ∑ x : CentralProduct F m n Z hneg γ, (commutantQuot x).card := by
  classical
  have hfiber :
      (Finset.univ.filter
        (fun p : CentralProduct F m n Z hneg γ × CentralProduct F m n Z hneg γ ↦
          p.1 * p.2 = p.2 * p.1)).card =
        ∑ x : CentralProduct F m n Z hneg γ,
          (Finset.univ.filter fun y : CentralProduct F m n Z hneg γ ↦ x * y = y * x).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simpa using hp
    · intro p₁ _ p₂ _ h
      ext
      · exact congrArg Sigma.fst h
      · exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · intro s hs
      exact ⟨(s.1, s.2), by simpa using hs, rfl⟩
  rw [hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx :
      (Finset.univ.filter fun y : CentralProduct F m n Z hneg γ ↦ x * y = y * x).card =
        ((Finset.univ : Finset Z) ×ˢ commutantQuot x).card := by
    refine Finset.card_bij (fun y _ ↦ (y.coeff, y.idx)) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_product]
      have hcomm : y ∈ commutant (CentralProduct F m n Z hneg γ) x :=
        mem_commutant_iff.mpr hy.2
      have hq : y.idx ∈ commutantQuot x := by
        simpa [toQuotZ_apply] using
          (mem_commutant_iff_toQuotZ_mem_commutantQuot (y := x) (x := y)).mp hcomm
      exact ⟨Finset.mem_univ y.coeff, hq⟩
    · intro y₁ _ y₂ _ h
      exact ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rintro ⟨z, v⟩ hzv
      rw [Finset.mem_product] at hzv
      refine ⟨⟨z, v⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      have hq : (⟨z, v⟩ : CentralProduct F m n Z hneg γ).toQuotZ ∈ commutantQuot x := by
        simpa [toQuotZ_apply] using hzv.2
      exact ⟨Finset.mem_univ _,
        mem_commutant_iff.mp
          ((mem_commutant_iff_toQuotZ_mem_commutantQuot (y := x) (x := ⟨z, v⟩)).mpr hq)⟩
  rw [hx, Finset.card_product, Finset.card_univ]

/-- General closed-form formula for the commutativity degree `ℙ_c(D_1 ∗ ⋯ ∗ D_m)` of the central
product of `m` `n`-fold Cayley–Dickson loops over a finite subgroup `Z ≤ Fˣ`:
`ℙ_c(A_m) = 1/2 + 1/2 · ((1 + (2^n - 1)(2p - 1)) / 2^n)^m`, where `p = 1 / 2^{n - 1}`
(`jonas18583.tex`, §3, Theorem 3.2 L80–82, Equation `(♣)` L103–106, Remark 3.5 L139–141). -/
theorem commutativityDegree_centralProduct_eq [Fintype Z] (h2 : (2 : F) ≠ 0) :
    let p : ℚ := 1 / (2 : ℚ) ^ (n - 1)
    commutativityDegree (CentralProduct F m n Z hneg γ) =
      1 / 2 + 1 / 2 * ((1 + ((2 : ℚ) ^ n - 1) * (2 * p - 1)) / (2 : ℚ) ^ n) ^ m := by
  classical
  have : Nonempty Z := ⟨1⟩
  rw [commutativityDegree_def, card_commuting_pairs_eq_card_Z_sq_mul_sum, card_eq]
  push_cast
  have hZ_ne : (Fintype.card Z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2mn_ne : ((2 : ℚ) ^ (m * n)) ≠ 0 := by positivity
  have hdiv_sum :
      ((Fintype.card Z : ℚ) *
          (∑ x : CentralProduct F m n Z hneg γ, ((commutantQuot x).card : ℚ))) /
        ((Fintype.card Z : ℚ) * (2 : ℚ) ^ (m * n)) ^ 2 =
        (1 / ((Fintype.card Z : ℚ) * (2 : ℚ) ^ (m * n))) *
          ∑ x : CentralProduct F m n Z hneg γ,
            ((commutantQuot x).card : ℚ) / (2 : ℚ) ^ (m * n) := by
    rw [← Finset.sum_div]
    field_simp
  rw [hdiv_sum]
  set p : ℚ := 1 / (2 : ℚ) ^ (n - 1)
  have hterm :
      (∑ x : CentralProduct F m n Z hneg γ,
          ((commutantQuot x).card : ℚ) / (2 : ℚ) ^ (m * n)) =
        ∑ x : CentralProduct F m n Z hneg γ,
          (1 / 2 + 1 / 2 * (2 * p - 1) ^ rank x) :=
    Finset.sum_congr rfl fun x _ ↦ card_commutantQuot_div_eq_of_rank h2 x rfl
  rw [hterm]
  have hpart :
      (∑ x : CentralProduct F m n Z hneg γ, (1 / 2 + 1 / 2 * (2 * p - 1) ^ rank x)) =
        ∑ k ∈ Finset.range (m + 1),
          ((Finset.univ.filter fun x : CentralProduct F m n Z hneg γ ↦ rank x = k).card : ℚ) *
            (1 / 2 + 1 / 2 * (2 * p - 1) ^ k) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun x : CentralProduct F m n Z hneg γ ↦ rank x)
      (t := Finset.range (m + 1))
      (fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (rank_le x)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst :
        (∑ x ∈ Finset.univ.filter (fun x : CentralProduct F m n Z hneg γ ↦ rank x = k),
            (1 / 2 + 1 / 2 * (2 * p - 1) ^ rank x)) =
          ∑ x ∈ Finset.univ.filter (fun x : CentralProduct F m n Z hneg γ ↦ rank x = k),
            (1 / 2 + 1 / 2 * (2 * p - 1) ^ k) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hpart]
  have h2n_ge : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
  have hsum_rank :
      (∑ k ∈ Finset.range (m + 1),
          ((Finset.univ.filter fun x : CentralProduct F m n Z hneg γ ↦ rank x = k).card : ℚ) *
            (1 / 2 + 1 / 2 * (2 * p - 1) ^ k)) =
        (Fintype.card Z : ℚ) *
          ((1 / 2) * ∑ k ∈ Finset.range (m + 1),
              (((2 : ℚ) ^ n - 1) ^ k * (1 : ℚ) ^ (m - k) * (m.choose k : ℚ)) +
            (1 / 2) * ∑ k ∈ Finset.range (m + 1),
              ((((2 : ℚ) ^ n - 1) * (2 * p - 1)) ^ k * (1 : ℚ) ^ (m - k) *
                (m.choose k : ℚ))) := by
    have h1 :
        (∑ k ∈ Finset.range (m + 1),
            ((Finset.univ.filter fun x : CentralProduct F m n Z hneg γ ↦ rank x = k).card : ℚ) *
              (1 / 2 + 1 / 2 * (2 * p - 1) ^ k)) =
          ∑ k ∈ Finset.range (m + 1),
            ((Fintype.card Z : ℚ) * ((1 / 2) * (((2 : ℚ) ^ n - 1) ^ k * (1 : ℚ) ^ (m - k) *
                (m.choose k : ℚ))) +
              (Fintype.card Z : ℚ) *
                ((1 / 2) * ((((2 : ℚ) ^ n - 1) * (2 * p - 1)) ^ k * (1 : ℚ) ^ (m - k) *
                  (m.choose k : ℚ)))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [card_rank_eq, one_pow, mul_one]
      push_cast [Nat.cast_sub h2n_ge]
      rw [mul_pow]
      ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← mul_add]
  rw [hsum_rank, ← add_pow ((2 : ℚ) ^ n - 1) 1 m,
    ← add_pow (((2 : ℚ) ^ n - 1) * (2 * p - 1)) 1 m, sub_add_cancel]
  have hpow_mn : (2 : ℚ) ^ (m * n) = ((2 : ℚ) ^ n) ^ m := by
    rw [mul_comm m n, pow_mul]
  rw [hpow_mn]
  have h2nm_ne : ((2 : ℚ) ^ n) ^ m ≠ 0 := by positivity
  rw [div_pow, add_comm 1 (((2 : ℚ) ^ n - 1) * (2 * p - 1))]
  field_simp

/-- **Corollary 3.3** (`jonas18583.tex`, §3, L108–110):
Let `L = D_1 ∗ D_2` be the central product of two `n`-fold Cayley–Dickson loops over `Z` with
`|Z| < ∞`. Then
`ℙ_c(L) = 1 - 6 · (1 / 2^n) + 22 · (1 / 4^n) - 24 · (1 / 8^n) + 8 · (1 / 16^n)`. -/
theorem commutativityDegree_centralProduct_two [Fintype Z] (h2 : (2 : F) ≠ 0)
    (γ : Fin 2 → Fin n → Z) :
    commutativityDegree (CentralProduct F 2 n Z hneg γ) =
      1 - 6 * (1 / (2 : ℚ) ^ n) + 22 * (1 / (4 : ℚ) ^ n) -
        24 * (1 / (8 : ℚ) ^ n) + 8 * (1 / (16 : ℚ) ^ n) := by
  rw [commutativityDegree_centralProduct_eq (m := 2) h2]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · norm_num
  · set q : ℚ := 1 / (2 : ℚ) ^ n
    have hq_inv : (2 : ℚ) ^ n * q = 1 := by
      dsimp [q]
      exact mul_one_div_cancel (by positivity)
    have hp : (1 / (2 : ℚ) ^ (n - 1)) = 2 * q := by
      dsimp [q]
      have hpow_n : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ']
      rw [hpow_n]
      field_simp
    have h4 : (1 / (4 : ℚ) ^ n) = q ^ 2 := by
      dsimp [q]
      rw [one_div_pow, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    have h8 : (1 / (8 : ℚ) ^ n) = q ^ 3 := by
      dsimp [q]
      rw [one_div_pow, ← pow_mul, mul_comm n 3, pow_mul]
      norm_num
    have h16 : (1 / (16 : ℚ) ^ n) = q ^ 4 := by
      dsimp [q]
      rw [one_div_pow, ← pow_mul, mul_comm n 4, pow_mul]
      norm_num
    rw [hp, h4, h8, h16]
    have hfrac : (1 + ((2 : ℚ) ^ n - 1) * (2 * (2 * q) - 1)) / (2 : ℚ) ^ n =
        (1 + ((2 : ℚ) ^ n - 1) * (2 * (2 * q) - 1)) * q := by
      dsimp [q]
      ring
    rw [hfrac]
    calc
      1 / 2 + 1 / 2 * ((1 + ((2 : ℚ) ^ n - 1) * (2 * (2 * q) - 1)) * q) ^ 2
        = 1 / 2 + 1 / 2 * (q + ((2 : ℚ) ^ n * q - q) * (4 * q - 1)) ^ 2 := by ring
      _ = 1 / 2 + 1 / 2 * (q + (1 - q) * (4 * q - 1)) ^ 2 := by rw [hq_inv]
      _ = 1 - 6 * q + 22 * q ^ 2 - 24 * q ^ 3 + 8 * q ^ 4 := by ring

/-- **Remark 3.5** (`jonas18583.tex`, §3, L139–141):
Fixing `n ≥ 2` and taking `m → ∞` for `A_m = D_1 ∗ ⋯ ∗ D_m`, the commutativity degree satisfies
`lim_{m → ∞} ℙ_c(A_m) = 1 / 2`. -/
theorem tendsto_commutativityDegree_centralProduct_atTop [Fintype Z]
    (h2 : (2 : F) ≠ 0) (hn : 2 ≤ n) (γ : ∀ m : ℕ, Fin m → Fin n → Z) :
    Filter.Tendsto
      (fun m : ℕ ↦ (commutativityDegree (CentralProduct F m n Z hneg (γ m)) : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  let p : ℝ := 1 / (2 : ℝ) ^ (n - 1)
  let r : ℝ := (1 + ((2 : ℝ) ^ n - 1) * (2 * p - 1)) / (2 : ℝ) ^ n
  have hform : ∀ m : ℕ,
      (commutativityDegree (CentralProduct F m n Z hneg (γ m)) : ℝ) =
        1 / 2 + 1 / 2 * r ^ m := by
    intro m
    rw [commutativityDegree_centralProduct_eq h2]
    push_cast
    rfl
  simp_rw [hform]
  have hr_abs : |r| < 1 := by
    have hn1 : 1 ≤ n := by omega
    have h2p : (2 : ℝ) ^ n * p = 2 := by
      dsimp [p]
      rw [mul_one_div, div_eq_iff (by positivity)]
      norm_cast
      rw [← pow_succ', Nat.sub_add_cancel hn1]
    have hp_pos : 0 < p := by dsimp [p]; positivity
    have hp_le : p ≤ 1 / 2 := by
      dsimp [p]
      rw [one_div_le_one_div (by positivity) (by positivity)]
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ n - 1)
      simpa using this
    have hr_simp : r = -1 + 3 * p - p ^ 2 := by
      dsimp [r]
      rw [div_eq_iff (by positivity)]
      calc
        1 + ((2 : ℝ) ^ n - 1) * (2 * p - 1)
          = -(2 : ℝ) ^ n + 2 * ((2 : ℝ) ^ n * p) + 2 - 2 * p := by ring
        _ = -(2 : ℝ) ^ n + 2 * 2 + 2 - 2 * p := by rw [h2p]
        _ = -(2 : ℝ) ^ n + 3 * 2 - p * 2 := by ring
        _ = -(2 : ℝ) ^ n + 3 * ((2 : ℝ) ^ n * p) - p * ((2 : ℝ) ^ n * p) := by rw [h2p]
        _ = (-1 + 3 * p - p ^ 2) * (2 : ℝ) ^ n := by ring
    rw [hr_simp, abs_lt]
    constructor <;> nlinarith
  have hpow : Filter.Tendsto (fun m : ℕ ↦ r ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_abs
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) + 1 / 2 * r ^ m) Filter.atTop
      (nhds (1 / 2 + 1 / 2 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  simpa using hlim

end CentralProduct

/-! ### 5. Corollary 3.4: Sequence of Non-Commutative Di-Associative Loops with `ℙ_c(𝒦_n) → 1` -/

/-- The central sign subgroup `Z = {±1} ≤ ℚˣ` (`jonas18583.tex`, §2, L47). -/
def signSubgroupRat : Subgroup ℚˣ where
  carrier := {u : ℚˣ | u = 1 ∨ u = -1}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

theorem neg_one_mem_signSubgroupRat : (-1 : ℚˣ) ∈ signSubgroupRat :=
  Or.inr rfl

/-- Equivalence `signSubgroupRat ≃ Bool` witnessing `|{±1}| = 2`. -/
def signSubgroupRatEquivBool : signSubgroupRat ≃ Bool where
  toFun z := decide (z.val = -1)
  invFun b := if b then ⟨-1, neg_one_mem_signSubgroupRat⟩ else ⟨1, signSubgroupRat.one_mem⟩
  left_inv z := by
    rcases z.property with h1 | hneg1
    · simp [Subtype.ext_iff, h1]
    · simp [hneg1, Subtype.ext_iff]
  right_inv b := by
    cases b <;> decide

instance instFintypeSignSubgroupRat : Fintype signSubgroupRat :=
  Fintype.ofEquiv Bool signSubgroupRatEquivBool.symm

/-- The sequence of central products `𝒦_n = (-1, …, -1)_Z ∗ (-1, …, -1)_Z` of two `n`-fold
Cayley–Dickson loops over `Z = {±1} ≤ ℚˣ` (`jonas18583.tex`, §3, Corollary 3.4, L129–135). -/
abbrev KLoop (n : ℕ) : Type :=
  CentralProduct ℚ 2 n signSubgroupRat neg_one_mem_signSubgroupRat
    (fun _ _ ↦ ⟨-1, neg_one_mem_signSubgroupRat⟩)

/-- Every loop `𝒦_n` in the sequence is di-associative (`jonas18583.tex`, Abstract L12;
§2, L47; §3, Corollary 3.4, L129–135). -/
theorem isDiassociativeLoop_KLoop (n : ℕ) : Loop.IsDiassociativeLoop (KLoop n) :=
  isDiassociativeLoop_centralProduct

/-- For every `n ≥ 2`, `𝒦_n` is a non-commutative loop (`jonas18583.tex`, Abstract L12; §3,
Corollary 3.4, L129–135). -/
theorem not_isCommutative_KLoop {n : ℕ} (hn : 2 ≤ n) :
    ¬ Loop.IsCommutative (KLoop n) := by
  intro hcomm
  have h2pow : 2 < 2 ^ n := by
    calc
      2 < 2 ^ 2 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  let u₁ : Fin (2 ^ n) := ⟨1, by omega⟩
  let u₂ : Fin (2 ^ n) := ⟨2, h2pow⟩
  have hu₁0 : u₁ ≠ 0 := fun h ↦ by
    have hval : u₁.val = (0 : Fin (2 ^ n)).val := congrArg Fin.val h
    change 1 = 0 at hval
    omega
  have hu₂0 : u₂ ≠ 0 := fun h ↦ by
    have hval : u₂.val = (0 : Fin (2 ^ n)).val := congrArg Fin.val h
    change 2 = 0 at hval
    omega
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ by
    have hval : u₁.val = u₂.val := congrArg Fin.val h
    change 1 = 2 at hval
    omega
  let x : KLoop n := CentralProduct.factorEmbed 0 ⟨1, u₁⟩
  let y : KLoop n := CentralProduct.factorEmbed 0 ⟨1, u₂⟩
  have hxy : x * y = y * x := hcomm x y
  have hev := (CentralProduct.mul_comm_iff_even_anticommCount (by norm_num : (2 : ℚ) ≠ 0) x y).mp
    hxy
  have hcount : CentralProduct.anticommCount x.idx y.idx = 1 := by
    have hx0 : x.idx 0 = u₁ := by
      change (CentralProduct.factorEmbed (0 : Fin 2) ⟨1, u₁⟩).idx 0 = u₁
      rw [CentralProduct.factorEmbed_idx, CentralProduct.singleIdx_same]
    have hy0 : y.idx 0 = u₂ := by
      change (CentralProduct.factorEmbed (0 : Fin 2) ⟨1, u₂⟩).idx 0 = u₂
      rw [CentralProduct.factorEmbed_idx, CentralProduct.singleIdx_same]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hx1 : x.idx 1 = 0 := by
      change (CentralProduct.factorEmbed (0 : Fin 2) ⟨1, u₁⟩).idx 1 = 0
      rw [CentralProduct.factorEmbed_idx, CentralProduct.singleIdx_of_ne _ h10]
    have hy1 : y.idx 1 = 0 := by
      change (CentralProduct.factorEmbed (0 : Fin 2) ⟨1, u₂⟩).idx 1 = 0
      rw [CentralProduct.factorEmbed_idx, CentralProduct.singleIdx_of_ne _ h10]
    have hfilter :
        (Finset.univ.filter fun r : Fin 2 ↦ idxAnticomm (x.idx r) (y.idx r) = true) = {0} := by
      ext r
      fin_cases r
      · change (0 : Fin 2) ∈
          Finset.univ.filter (fun r : Fin 2 ↦ idxAnticomm (x.idx r) (y.idx r) = true) ↔
          (0 : Fin 2) ∈ ({0} : Finset (Fin 2))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          hx0, hy0, idxAnticomm_eq_true_iff]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨hu₁0, hu₂0, hu₁₂⟩⟩
      · change (1 : Fin 2) ∈
          Finset.univ.filter (fun r : Fin 2 ↦ idxAnticomm (x.idx r) (y.idx r) = true) ↔
          (1 : Fin 2) ∈ ({0} : Finset (Fin 2))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, h10,
          iff_false, hx1, hy1, idxAnticomm_zero_left]
        decide
    dsimp [CentralProduct.anticommCount, CentralProduct.anticommCountOn]
    rw [hfilter, Finset.card_singleton]
  rw [hcount] at hev
  exact Nat.not_even_one hev

/-- **Corollary 3.4** (`jonas18583.tex`, §3, L129–135):
The sequence of di-associative loops `{𝒦_n}_{n=1}^∞` (which are non-commutative for all `n ≥ 2`)
has commutativity degree approaching `1` as `n → ∞`: `lim_{n → ∞} ℙ_c(𝒦_n) = 1`. -/
theorem tendsto_commutativityDegree_KLoop_one :
    Filter.Tendsto
      (fun n : ℕ ↦ (commutativityDegree (KLoop n) : ℝ))
      Filter.atTop (nhds (1 : ℝ)) := by
  have hform : ∀ n : ℕ,
      (commutativityDegree (KLoop n) : ℝ) =
        1 - 6 * (1 / 2 : ℝ) ^ n + 22 * (1 / 4 : ℝ) ^ n -
          24 * (1 / 8 : ℝ) ^ n + 8 * (1 / 16 : ℝ) ^ n := by
    intro n
    rw [CentralProduct.commutativityDegree_centralProduct_two (by norm_num : (2 : ℚ) ≠ 0)]
    push_cast
    simp
  simp_rw [hform]
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h4 : Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h8 : Filter.Tendsto (fun n : ℕ ↦ (1 / 8 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h16 : Filter.Tendsto (fun n : ℕ ↦ (1 / 16 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (1 : ℝ) - 6 * (1 / 2 : ℝ) ^ n + 22 * (1 / 4 : ℝ) ^ n -
        24 * (1 / 8 : ℝ) ^ n + 8 * (1 / 16 : ℝ) ^ n)
      Filter.atTop
      (nhds (1 - 6 * 0 + 22 * 0 - 24 * 0 + 8 * 0)) :=
    (((tendsto_const_nhds.sub (tendsto_const_nhds.mul h2)).add
      (tendsto_const_nhds.mul h4)).sub (tendsto_const_nhds.mul h8)).add
        (tendsto_const_nhds.mul h16)
  simpa using hlim

/-- Existential statement of **Corollary 3.4** (`jonas18583.tex`, Abstract L12; §3, L129–135):
there exists a sequence of finite non-commutative di-associative loops `{𝒦_n}` whose
commutativity degree approaches `1`. -/
theorem exists_noncommutative_loop_seq_tendsto_commutativityDegree_one :
    ∃ (K : ℕ → Type) (_ : ∀ n, Loop (K n)) (_ : ∀ n, Fintype (K n)),
      (∀ n, Loop.IsDiassociativeLoop (K n)) ∧
      (∀ n, ¬ Loop.IsCommutative (K n)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (commutativityDegree (K n) : ℝ))
        Filter.atTop (nhds (1 : ℝ)) := by
  refine ⟨fun n ↦ KLoop (n + 2), fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun n ↦ isDiassociativeLoop_KLoop (n + 2), fun n ↦ not_isCommutative_KLoop (by omega), ?_⟩
  exact tendsto_commutativityDegree_KLoop_one.comp (Filter.tendsto_add_atTop_nat 2)

end Papers.arxiv_2603_20495
