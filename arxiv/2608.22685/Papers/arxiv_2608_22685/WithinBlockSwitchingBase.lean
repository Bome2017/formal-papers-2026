module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Soft GRAND under Channel
   Switching and Drift", arXiv:2608.22685 (v2), https://arxiv.org/abs/2608.22685. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2608_22685.DynamicReliability
public import Papers.arxiv_2608_22685.RankCollision
/-! # Within-Block Switching Admissible Paths, Mixture Penalties, and DP Table
Base definitions and finite-block bounds for Section IV and Section VI of Behrooz Razeghi,
*Soft GRAND under Channel Switching and Drift* (`arXiv:2608.22685v2`,
`main_arXiv_v2.tex` lines `248–345, 563–576`).
See `Papers.arxiv_2608_22685.WithinBlockSwitching` for the capacity theorem and witness. -/
public section
noncomputable section
open scoped BigOperators
namespace Papers.arxiv_2608_22685
/-! ### 1. Switch count and admissible state-path classes -/
/-- Number of state transitions $\sum_{i=2}^n \mathbf{1}\{s_i \ne s_{i-1}\}$ along `s`. -/
@[expose] def switchCount : ∀ {n K : ℕ}, (Fin n → Fin K) → ℕ
  | 0, _, _ | 1, _, _ => 0
  | n + 2, _, s => switchCount (Fin.init s) +
      if s (Fin.last (n + 1)) ≠ s (Fin.castSucc (Fin.last n)) then 1 else 0
@[simp, grind =] theorem switchCount_zero {K : ℕ} (s : Fin 0 → Fin K) : switchCount s = 0 := rfl
@[simp, grind =] theorem switchCount_one {K : ℕ} (s : Fin 1 → Fin K) : switchCount s = 0 := rfl
@[simp] theorem switchCount_succ_succ {n K : ℕ} (s : Fin (n + 2) → Fin K) : switchCount s =
    switchCount (Fin.init s) + if s (Fin.last (n + 1)) ≠
      s (Fin.castSucc (Fin.last n)) then 1 else 0 := rfl
theorem switchCount_eq_sum : ∀ {n K : ℕ} (s : Fin n → Fin K), switchCount s = ∑ i : Fin (n - 1),
    if s ⟨i.1 + 1, by omega⟩ ≠ s ⟨i.1, by omega⟩ then 1 else 0
  | 0, _, _ | 1, _, _ => by simp
  | n + 2, _, s => by
    rw [switchCount_succ_succ, switchCount_eq_sum (Fin.init s)]
    exact (Fin.sum_univ_castSucc fun i : Fin (n + 1) ↦ if s ⟨i.1 + 1, by omega⟩ ≠ s ⟨i.1, by omega⟩
      then 1 else 0).symm
theorem switchCount_comp_of_injective : ∀ {n K : ℕ} {f : Fin K → Fin K} (_hf : Function.Injective f)
    (s : Fin n → Fin K), switchCount (f ∘ s) = switchCount s
  | 0, _, _, _, _ | 1, _, _, _, _ => rfl
  | n + 2, _, f, hf, s => by
    rw [switchCount_succ_succ, ← Fin.comp_init, switchCount_comp_of_injective hf (Fin.init s),
      switchCount_succ_succ]; simp [hf.ne_iff]
/-- Constant state path of length `n` staying in state `k : Fin K`. -/
@[expose] def constPath {K : ℕ} (n : ℕ) (k : Fin K) : Fin n → Fin K := fun _ ↦ k
@[simp, grind =] theorem switchCount_constPath {K : ℕ} (n : ℕ) (k : Fin K) :
    switchCount (constPath n k) = 0 := by rw [switchCount_eq_sum]; simp [constPath]
/-- Admissible state-path class $\mathcal{S}_n(S_n)$. -/
@[expose] def admissiblePaths (K n S : ℕ) : Finset (Fin n → Fin K) :=
  Finset.univ.filter (switchCount · ≤ S)
@[simp, grind =] theorem mem_admissiblePaths {K n S : ℕ} {s : Fin n → Fin K} :
    s ∈ admissiblePaths K n S ↔ switchCount s ≤ S := by simp [admissiblePaths]
theorem constPath_mem_admissiblePaths {K : ℕ} (n S : ℕ) (k : Fin K) :
    constPath n k ∈ admissiblePaths K n S := by simp
theorem admissiblePaths_nonempty {K : ℕ} (hK : 0 < K) (n S : ℕ)
    : (admissiblePaths K n S).Nonempty :=
  ⟨constPath n ⟨0, hK⟩, constPath_mem_admissiblePaths n S ⟨0, hK⟩⟩
/-- Fixed-initial-state admissible path class $\mathcal{S}_{n,k_0}(S)$ (`main_arXiv_v2.tex:567`). -/
@[expose] def admissiblePathsFrom (K n S : ℕ) (k₀ : Fin K) : Finset (Fin n → Fin K) :=
  (admissiblePaths K n S).filter fun s ↦ ∀ h : 0 < n, s ⟨0, h⟩ = k₀
@[simp] theorem mem_admissiblePathsFrom_succ {K n S : ℕ} {k₀ : Fin K} {s : Fin (n + 1) → Fin K} :
    s ∈ admissiblePathsFrom K (n + 1) S k₀ ↔ switchCount s ≤ S ∧ s 0 = k₀ := by
  simp only [admissiblePathsFrom, Finset.mem_filter, mem_admissiblePaths, Nat.succ_pos,
    forall_true_left]; rfl
/-- State paths of length `n` ending in state `k` with `switchCount s = ℓ`. -/
@[expose] def pathsEndingWithSwitches (K n ℓ : ℕ) (k : Fin K) : Finset (Fin n → Fin K) :=
  Finset.univ.filter fun s ↦ switchCount s = ℓ ∧
    ∀ h : 0 < n, s ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ = k
@[simp] theorem mem_pathsEndingWithSwitches_succ {K n ℓ : ℕ} {k : Fin K} {s : Fin (n + 1) → Fin K} :
    s ∈ pathsEndingWithSwitches K (n + 1) ℓ k ↔ switchCount s = ℓ ∧ s (Fin.last n) = k := by
  simp only [pathsEndingWithSwitches, Finset.mem_filter, Finset.mem_univ, true_and, Nat.succ_pos,
    forall_true_left]; rfl
/-! ### 2. Structural decomposition and exact path-class cardinality -/
private lemma pathsEndSw_one_zero {K : ℕ} (k : Fin K) : pathsEndingWithSwitches K 1 0 k =
    {constPath 1 k} := by
  ext s; simp only [mem_pathsEndingWithSwitches_succ, switchCount_one, true_and,
    Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i (Fin.last 0), h]; rfl,
    fun h ↦ by subst h; rfl⟩
private lemma pathsEndSw_one_succ {K : ℕ} (ℓ : ℕ) (k : Fin K) : pathsEndingWithSwitches K 1 (ℓ +
    1) k = ∅ := by
  ext s; simp [mem_pathsEndingWithSwitches_succ]
private lemma disjoint_pathsEndSw {K n ℓ₁ ℓ₂ : ℕ} {k₁ k₂ : Fin K} (h : ℓ₁ ≠ ℓ₂ ∨ k₁ ≠ k₂) :
    Disjoint (pathsEndingWithSwitches K (n + 1) ℓ₁ k₁) (pathsEndingWithSwitches K (n +
      1) ℓ₂ k₂) := by
  rw [Finset.disjoint_left]; intro s hs₁ hs₂; rw [mem_pathsEndingWithSwitches_succ] at hs₁ hs₂
  rcases h with hℓ | hk <;> [exact hℓ (hs₁.1.symm.trans hs₂.1); exact hk (hs₁.2.symm.trans hs₂.2)]
private lemma pathsEndSw_ss_zero {K n : ℕ} (k : Fin K) : pathsEndingWithSwitches K (n + 2) 0 k =
    (pathsEndingWithSwitches K (n + 1) 0 k).map
      ⟨fun s₀ ↦ Fin.snoc s₀ k, Fin.snoc_left_injective (α := fun _ ↦ Fin K) k⟩ := by
  ext s; simp only [mem_pathsEndingWithSwitches_succ, Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨hsw, hlast⟩ ↦ ?_, fun ⟨s₀, ⟨hsw0, hlast0⟩, hs⟩ ↦ by subst hs; simp [hsw0, hlast0]⟩
  rw [switchCount_succ_succ, hlast] at hsw
  simp only [Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false, ne_eq,
    Decidable.not_not] at hsw
  refine ⟨Fin.init s, ⟨hsw.1, hsw.2.symm⟩, ?_⟩; conv_rhs => rw [← Fin.snoc_init_self s, hlast]
private lemma pathsEndSw_ss_succ {K n ℓ : ℕ} (k : Fin K) : pathsEndingWithSwitches K (n + 2) (ℓ +
    1) k =
    ((pathsEndingWithSwitches K (n + 1) (ℓ + 1) k) ∪ (Finset.univ.erase k).biUnion
      (fun j ↦ pathsEndingWithSwitches K (n + 1) ℓ j)).map
      ⟨fun s₀ ↦ Fin.snoc s₀ k, Fin.snoc_left_injective (α := fun _ ↦ Fin K) k⟩ := by
  ext s; simp only [mem_pathsEndingWithSwitches_succ, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨fun ⟨hsw, hlast⟩ ↦ ?_, ?_⟩
  · rw [switchCount_succ_succ, hlast] at hsw
    refine ⟨Fin.init s, ?_, by conv_rhs => rw [← Fin.snoc_init_self s, hlast]⟩
    by_cases hprev : s (Fin.castSucc (Fin.last n)) = k
    · simp only [hprev, ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at hsw; exact Or.inl ⟨hsw,
      hprev⟩
    · simp only [ne_eq, Ne.symm hprev, not_false_eq_true, ↓reduceIte,
      Nat.add_right_cancel_iff] at hsw
      exact Or.inr ⟨s (Fin.castSucc (Fin.last n)), hprev, hsw, rfl⟩
  · rintro ⟨s₀, (⟨hsw0, hlast0⟩ | ⟨j, hjk, hsw0, hlast0⟩), rfl⟩ <;> [simp [hsw0,
    hlast0]; simp [hsw0, hlast0, Ne.symm hjk]]
private lemma sum_pathsEndSw_ss_zero {K n : ℕ} {M : Type*} [AddCommMonoid M] (k : Fin K)
    (f : (Fin (n + 2) → Fin K) → M) : (∑ s ∈ pathsEndingWithSwitches K (n + 2) 0 k, f s) =
      ∑ s₀ ∈ pathsEndingWithSwitches K (n + 1) 0 k, f (Fin.snoc s₀ k) := by
  rw [pathsEndSw_ss_zero, Finset.sum_map]; rfl
private lemma sum_pathsEndSw_ss_succ {K n ℓ : ℕ} {M : Type*} [AddCommMonoid M] (k : Fin K)
    (f : (Fin (n + 2) → Fin K) → M) : (∑ s ∈ pathsEndingWithSwitches K (n + 2) (ℓ + 1) k, f s) =
      (∑ s₀ ∈ pathsEndingWithSwitches K (n + 1) (ℓ + 1) k, f (Fin.snoc s₀ k)) +
        ∑ j ∈ Finset.univ.erase k, ∑ s₀ ∈ pathsEndingWithSwitches K (n +
          1) ℓ j, f (Fin.snoc s₀ k) := by
  rw [pathsEndSw_ss_succ, Finset.sum_map, Finset.sum_union, Finset.sum_biUnion]
  · rfl
  · intro j₁ _ j₂ _ hj; exact disjoint_pathsEndSw (Or.inr hj)
  · rw [Finset.disjoint_biUnion_right]; intro j hj
    exact disjoint_pathsEndSw (Or.inr (Finset.mem_erase.mp hj).1.symm)
private lemma sum_admissiblePaths_succ {K n S : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (n + 1) → Fin K) → M) : (∑ s ∈ admissiblePaths K (n + 1) S, f s) =
      ∑ ℓ ∈ Finset.range (S + 1), ∑ k : Fin K, ∑ s ∈ pathsEndingWithSwitches K (n +
        1) ℓ k, f s := by
  have hpart : admissiblePaths K (n + 1) S = (Finset.range (S + 1)).biUnion (fun ℓ ↦
      Finset.univ.biUnion (fun k : Fin K ↦ pathsEndingWithSwitches K (n + 1) ℓ k)) := by
    ext s; simp only [mem_admissiblePaths, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ,
      mem_pathsEndingWithSwitches_succ, true_and, exists_eq_right', Nat.lt_succ_iff]
  rw [hpart, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_biUnion fun _ _ _ _ hk ↦ disjoint_pathsEndSw (Or.inr hk)
  · intro ℓ₁ _ ℓ₂ _ hℓ; change Disjoint _ _; rw [Finset.disjoint_biUnion_left]; intro _ _
    rw [Finset.disjoint_biUnion_right]; intro _ _; exact disjoint_pathsEndSw (Or.inl hℓ)
theorem card_pathsEndingWithSwitches (K : ℕ) : ∀ (n ℓ : ℕ) (k : Fin K),
    (pathsEndingWithSwitches K (n + 1) ℓ k).card = n.choose ℓ * (K - 1) ^ ℓ
  | 0, 0, k => by simp [pathsEndSw_one_zero]
  | 0, _ + 1, k => by simp [pathsEndSw_one_succ]
  | n + 1, 0, k => by
    rw [Finset.card_eq_sum_ones, sum_pathsEndSw_ss_zero, ← Finset.card_eq_sum_ones,
      card_pathsEndingWithSwitches K n 0 k]; simp
  | n + 1, ℓ + 1, k => by
    have hk_card : (Finset.univ.erase k).card = K - 1 := (by simp [Finset.card_erase_of_mem])
    rw [Finset.card_eq_sum_ones, sum_pathsEndSw_ss_succ]
    simp_rw [← Finset.card_eq_sum_ones, card_pathsEndingWithSwitches K n (ℓ + 1) k,
      card_pathsEndingWithSwitches K n ℓ, Finset.sum_const, hk_card, smul_eq_mul]
    rw [Nat.choose_succ_succ, pow_succ]; ring
theorem card_admissiblePaths (K n S : ℕ) : (admissiblePaths K (n + 1) S).card =
    K * ∑ j ∈ Finset.range (S + 1), n.choose j * (K - 1) ^ j := by
  rw [Finset.card_eq_sum_ones, sum_admissiblePaths_succ]
  simp_rw [← Finset.card_eq_sum_ones, card_pathsEndingWithSwitches, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
private lemma card_admPathsFrom_eq {K n S : ℕ} (k₁ k₂ : Fin K) :
    (admissiblePathsFrom K (n + 1) S k₁).card = (admissiblePathsFrom K (n + 1) S k₂).card := by
  refine Finset.card_bij (fun s _ ↦ Equiv.swap k₁ k₂ ∘ s) ?_ ?_ ?_
  · intro s hs; rw [mem_admissiblePathsFrom_succ] at hs ⊢
    rw [switchCount_comp_of_injective (Equiv.swap k₁ k₂).injective]; exact ⟨hs.1, by simp [hs.2]⟩
  · intro _ _ _ _ hEq; funext i; exact (Equiv.swap k₁ k₂).injective (congrFun hEq i)
  · intro s hs; rw [mem_admissiblePathsFrom_succ] at hs
    refine ⟨Equiv.swap k₁ k₂ ∘ s, ?_, by funext i; simp⟩
    rw [mem_admissiblePathsFrom_succ, switchCount_comp_of_injective (Equiv.swap k₁ k₂).injective]
    exact ⟨hs.1, by simp [hs.2]⟩
theorem card_admissiblePathsFrom (K n S : ℕ) (k₀ : Fin K) : (admissiblePathsFrom K (n +
    1) S k₀).card =
    ∑ j ∈ Finset.range (S + 1), n.choose j * (K - 1) ^ j := by
  have hpart : admissiblePaths K (n + 1) S = Finset.univ.biUnion (fun k : Fin K ↦
      admissiblePathsFrom K (n + 1) S k) := by ext s; simp [mem_admissiblePathsFrom_succ]
  have hcard : (admissiblePaths K (n + 1) S).card =
    K * (admissiblePathsFrom K (n + 1) S k₀).card := by
    rw [hpart, Finset.card_biUnion]
    · simp_rw [card_admPathsFrom_eq _ k₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    · intro _ _ _ _ hk; change Disjoint _ _; rw [Finset.disjoint_left]; intro s hs₁ hs₂
      rw [mem_admissiblePathsFrom_succ] at hs₁ hs₂; exact hk (hs₁.2.symm.trans hs₂.2)
  exact Nat.eq_of_mul_eq_mul_left k₀.pos (hcard.symm.trans (card_admissiblePaths K n S))
theorem sectionVI_path_counts_K2_n10 : (9 : ℕ).choose 0 = 1 ∧ (9 : ℕ).choose 1 = 9 ∧ (9 : ℕ).choose
    2 = 36 ∧ (9 : ℕ).choose 3 = 84 ∧ (admissiblePathsFrom 2 10 0 0).card = 1 ∧ (admissiblePathsFrom
    2 10 1 0).card = 10 ∧ (admissiblePathsFrom 2 10 2 0).card = 46 ∧ (admissiblePathsFrom 2 10 3
    0).card = 130 := by simp only [card_admissiblePathsFrom (K := 2) (n := 9)]; decide
/-! ### 3. Path-conditioned posterior and equal-weight switching mixture -/
section SwitchingMixture
variable {K n : ℕ} {R A : Type*}
/-- Path-conditioned product posterior $p_{s^n,n}(e^n \mid r^n) = \prod_{i=1}^n p_{s_i}(e_i \mid
r_i)$ (`main_arXiv_v2.tex:255`). -/
@[expose] def pathPosterior (p : Fin K → R → A → ℝ) (s : Fin n → Fin K) (r : Fin n → R)
    (e : Fin n → A) : ℝ := ∏ i : Fin n, p (s i) (r i) (e i)
theorem pathPosterior_def (p : Fin K → R → A → ℝ) (s : Fin n → Fin K) (r : Fin n → R)
    (e : Fin n → A) : pathPosterior p s r e = ∏ i : Fin n, p (s i) (r i) (e i) := rfl
theorem pathPosterior_snoc {m : ℕ} (p : Fin K → R → A → ℝ) (s₀ : Fin m → Fin K) (k : Fin K)
    (r : Fin (m + 1) → R) (e : Fin (m + 1) → A) : pathPosterior p (Fin.snoc s₀ k) r e =
      p k (r (Fin.last m)) (e (Fin.last m)) * pathPosterior p s₀ (Fin.init r) (Fin.init e) := by
  unfold pathPosterior; rw [Fin.prod_univ_castSucc, mul_comm]
  congr 1 <;> [simp; exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.init_def]]
theorem pathPosterior_nonneg {p : Fin K → R → A → ℝ} (s : Fin n → Fin K) {r : Fin n → R}
    {e : Fin n → A} (hp : ∀ k i, 0 ≤ p k (r i) (e i)) : 0 ≤ pathPosterior p s r e :=
  Finset.prod_nonneg fun i _ ↦ hp (s i) i
theorem selfInfo_pathPosterior (a : ℝ) {p : Fin K → R → A → ℝ} (s : Fin n → Fin K) {r : Fin n → R}
    {e : Fin n → A} (hp : ∀ i, 0 < p (s i) (r i) (e i)) :
    selfInfo a (pathPosterior p s r) e = ∑ i : Fin n, selfInfo a (p (s i) (r i)) (e i) := by
  simp only [selfInfo_def, pathPosterior, Real.logb]
  rw [Real.log_prod fun i _ ↦ (hp i).ne', Finset.sum_div, ← Finset.sum_neg_distrib]
/-- Equal-weight switching mixture $Q_n^{\mathrm{sw}}(e^n \mid r^n)$. -/
@[expose] def switchingMixture (p : Fin K → R → A → ℝ) (S : ℕ) (r : Fin n → R) (e : Fin n →
  A) : ℝ :=
  (∑ s ∈ admissiblePaths K n S, pathPosterior p s r e) / ((admissiblePaths K n S).card : ℝ)
/-- Fixed-initial-state switching mixture $Q_{n,k_0}^{\mathrm{sw}}(e^n \mid r^n)$
(`main_arXiv_v2.tex:567`). -/
@[expose] def switchingMixtureFrom (p : Fin K → R → A → ℝ) (S : ℕ) (k₀ : Fin K) (r : Fin n → R)
    (e : Fin n → A) : ℝ :=
  (∑ s ∈ admissiblePathsFrom K n S k₀,
    pathPosterior p s r e) / ((admissiblePathsFrom K n S k₀).card : ℝ)
/-- Path-conditioned block observation marginal probability $\prod_{i=1}^n q_{s_i}(r_i)$. -/
@[expose] def pathObsProb (q : Fin K → R → ℝ) (s : Fin n → Fin K) (r : Fin n → R) : ℝ :=
  ∏ i, q (s i) (r i)
theorem pathObsProb_def (q : Fin K → R → ℝ) (s : Fin n → Fin K) (r : Fin n → R) :
    pathObsProb q s r = ∏ i, q (s i) (r i) := rfl
/-- Path-conditioned joint observation-correction probability $\mathbb{P}_{s^n}(r^n, e^n)$. -/
@[expose] def pathJointProb (q : Fin K → R → ℝ) (p : Fin K → R → A → ℝ) (s : Fin n → Fin K)
    (r : Fin n → R) (e : Fin n → A) : ℝ := pathObsProb q s r * pathPosterior p s r e
theorem pathObsProb_nonneg {q : Fin K → R → ℝ} (s : Fin n → Fin K) {r : Fin n → R}
    (hq : ∀ k i, 0 ≤ q k (r i)) : 0 ≤ pathObsProb q s r := Finset.prod_nonneg fun i _ ↦ hq (s i) i
theorem pathJointProb_nonneg {q : Fin K → R → ℝ} {p : Fin K → R → A → ℝ} (s : Fin n → Fin K)
    {r : Fin n → R} {e : Fin n → A} (hq : ∀ k i, 0 ≤ q k (r i)) (hp : ∀ k i, 0 ≤ p k (r i) (e i)) :
    0 ≤ pathJointProb q p s r e := mul_nonneg (pathObsProb_nonneg s hq) (pathPosterior_nonneg s hp)
theorem sum_pathObsProb_eq_one [Fintype R] {q : Fin K → R → ℝ} (s : Fin n → Fin K)
    (hq_sum : ∀ k, (∑ r₀ : R, q k r₀) = 1) : (∑ r : Fin n → R, pathObsProb q s r) = 1 := by
  unfold pathObsProb; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ ↦ hq_sum (s i)
variable [Fintype A]
theorem sum_pathPosterior_eq_one {p : Fin K → R → A → ℝ} (s : Fin n → Fin K) {r : Fin n → R}
    (hsum : ∀ k i, (∑ e : A, p k (r i) e) = 1) : (∑ e : Fin n → A, pathPosterior p s r e) = 1 := by
  unfold pathPosterior; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ ↦ hsum (s i) i
theorem sum_switchingMixture_eq_one_of_nonempty {p : Fin K → R → A → ℝ} {S : ℕ}
    (hne : (admissiblePaths K n S).Nonempty) {r : Fin n →
      R} (hsum : ∀ k i, (∑ e : A, p k (r i) e) = 1) :
    (∑ e : Fin n → A, switchingMixture p S r e) = 1 := by
  simp_rw [switchingMixture, ← Finset.sum_div]; rw [Finset.sum_comm]
  simp_rw [sum_pathPosterior_eq_one _ hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne')
theorem sum_pathJointProb_mul_prod [Fintype R] (q : Fin K → R → ℝ) (p : Fin K → R → A → ℝ)
    (s : Fin n → Fin K) (f : Fin n → R → A → ℝ) : (∑ r : Fin n → R, ∑ e : Fin n → A,
    pathJointProb q p s r e * ∏ i : Fin n, f i (r i) (e i)) = ∏ i : Fin n, ∑ r₀ : R, ∑ e₀ : A,
    q (s i) r₀ * p (s i) r₀ e₀ * f i r₀ e₀ := by
  unfold pathJointProb pathObsProb pathPosterior
  have h1 : ∀ r : Fin n → R, (∑ e : Fin n → A, (∏ i, q (s i) (r i)) * (∏ i, p (s i) (r i) (e i)) *
      ∏ i, f i (r i) (e i)) =
        ∏ i : Fin n, ∑ e₀ : A, q (s i) (r i) * p (s i) (r i) e₀ * f i (r i) e₀ :=
    fun r ↦ by
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum fun i e₀ ↦ q (s i) (r i) * p (s i) (r i) e₀ * f i (r i) e₀).symm
  simp_rw [h1]; exact (Fintype.prod_sum fun i r₀ ↦ ∑ e₀ : A,
    q (s i) r₀ * p (s i) r₀ e₀ * f i r₀ e₀).symm
end SwitchingMixture
/-! ### 4. Theorem 2: State-path posterior mixture under switching -/
variable {K n : ℕ} {R A : Type*}
/-- Switching mixture log-cardinality penalty $r_n^{\mathrm{sw}} = \log_a |\mathcal{S}_n(S_n)|$
(`main_arXiv_v2.tex:259`). -/
@[expose] def switchingPenalty (a : ℝ) (K n S : ℕ) : ℝ :=
  Real.logb a ((admissiblePaths K n S).card : ℝ)
private lemma logb_div_pathSet_avg_le {a : ℝ} (ha : 1 < a) {p : Fin K → R → A →
    ℝ} {P : Finset (Fin n → Fin K)}
    {s : Fin n → Fin K} (hs : s ∈ P) {r : Fin n → R} {e : Fin n →
      A} (hp : ∀ k i, 0 ≤ p k (r i) (e i))
    (hpos : 0 < pathPosterior p s r e) :
    Real.logb a (pathPosterior p s r e / ((∑ s' ∈ P, pathPosterior p s' r e) / (P.card : ℝ))) ≤
      Real.logb a (P.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hs⟩)
  have hlow := div_le_div_of_nonneg_right (Finset.single_le_sum (fun s' _ ↦ pathPosterior_nonneg
    s' hp) hs)
    (Nat.cast_nonneg P.card)
  have hQ_pos := (div_pos hpos hcard_pos).trans_le hlow
  refine (Real.logb_le_logb ha (div_pos hpos hQ_pos) hcard_pos).mpr ?_
  rw [div_le_iff₀ hQ_pos, mul_comm]; exact (div_le_iff₀ hcard_pos).mp hlow
theorem logb_div_switchingMixture_le {a : ℝ} (ha : 1 < a) {p : Fin K → R → A → ℝ} {S : ℕ}
    {s : Fin n → Fin K} (hs : s ∈ admissiblePaths K n S) {r : Fin n → R} {e : Fin n → A}
    (hp : ∀ k i, 0 ≤ p k (r i) (e i)) (hpos : 0 < pathPosterior p s r e) :
    Real.logb a (pathPosterior p s r e / switchingMixture p S r e) ≤ switchingPenalty a K n S :=
  logb_div_pathSet_avg_le ha hs hp hpos
theorem logb_div_switchingMixtureFrom_le {a : ℝ} (ha : 1 < a) {p : Fin K → R → A → ℝ} {S : ℕ}
    {k₀ : Fin K} {s : Fin n → Fin K} (hs : s ∈ admissiblePathsFrom K n S k₀) {r : Fin n → R}
    {e : Fin n → A} (hp : ∀ k i, 0 ≤ p k (r i) (e i)) (hpos : 0 < pathPosterior p s r e) :
    Real.logb a (pathPosterior p s r e / switchingMixtureFrom p S k₀ r e) ≤
      Real.logb a ((admissiblePathsFrom K n S k₀).card : ℝ) := logb_div_pathSet_avg_le ha hs hp hpos
theorem posLogMismatch_switchingMixture_le {a : ℝ} (ha : 1 < a) {p : Fin K → R → A → ℝ} {S : ℕ}
    {s : Fin n → Fin K} (hs : s ∈ admissiblePaths K n S) {r : Fin n → R} {e : Fin n → A}
    (hp : ∀ k i, 0 ≤ p k (r i) (e i)) (hpos : 0 < pathPosterior p s r e) :
    posLogMismatch a (pathPosterior p s r) (switchingMixture p S r) e ≤
      switchingPenalty a K n S := by
  rw [posLogMismatch_def, posPart_def]; exact max_le (logb_div_switchingMixture_le ha hs hp hpos)
    (Real.logb_nonneg ha (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨s, hs⟩)))
theorem logb_queryRank_switchingMixture_le [Fintype A] {a : ℝ} (ha : 1 < a) {p : Fin K → R → A → ℝ}
    {S : ℕ} {s : Fin n → Fin K} (hs : s ∈ admissiblePaths K n S) {r : Fin n → R} {e : Fin n → A}
    (hp0 : ∀ k i u, 0 ≤ p k (r i) u) (hp1 : ∀ k i, (∑ u : A, p k (r i) u) = 1)
    (hp_pos : ∀ i, 0 < p (s i) (r i) (e i)) : Real.logb a (queryRank (switchingMixture p S r) e) ≤
      (∑ i : Fin n, selfInfo a (p (s i) (r i)) (e i)) + switchingPenalty a K n S := by
  have hP : 0 < pathPosterior p s r e := Finset.prod_pos fun i _ ↦ hp_pos i
  have hC : (0 : ℝ) < ((admissiblePaths K n S).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hs⟩)
  have hQ : 0 < switchingMixture p S r e := (div_pos hP hC).trans_le (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun s' _ ↦ pathPosterior_nonneg s' fun k i ↦ hp0 k i (e i)) hs)
      (Nat.cast_nonneg _))
  have hrm := logb_queryRank_le_selfInfo_add_posLogMismatch (Q := switchingMixture p S r) ha (fun u
    ↦ div_nonneg (Finset.sum_nonneg fun s' _ ↦ pathPosterior_nonneg s' fun k i ↦ hp0 k i (u i))
    (Nat.cast_nonneg _)) (sum_switchingMixture_eq_one_of_nonempty ⟨s, hs⟩ hp1).le hP hQ
  have hmis := posLogMismatch_switchingMixture_le ha hs (fun k i ↦ hp0 k i (e i)) hP
  rw [selfInfo_pathPosterior a s hp_pos] at hrm; linarith
private lemma choose_le_succ_pow : ∀ m j : ℕ, m.choose j ≤ (m + 1) ^ j
  | 0, 0 | 0, _ + 1 | _ + 1, 0 => by simp
  | m + 1, j + 1 => by
    rw [Nat.choose_succ_succ, pow_succ']
    refine (Nat.add_le_add (choose_le_succ_pow m j) (choose_le_succ_pow m (j + 1))).trans ?_
    rw [show (m + 1) ^ j + (m + 1) ^ (j + 1) = (m + 2) * (m + 1) ^ j by rw [pow_succ']; ring]
    exact Nat.mul_le_mul_left (m + 2) (Nat.pow_le_pow_left (Nat.le_succ (m + 1)) j)
theorem card_admissiblePaths_le {K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (S : ℕ) :
    (admissiblePaths K n S).card ≤ K * ((S + 1) * (n * (K - 1)) ^ S) := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn; rw [← hn_eq, card_admissiblePaths, hn_eq]
  refine Nat.mul_le_mul_left K ((Finset.sum_le_sum (g := fun _ ↦ (n * (K - 1)) ^ S) fun j hj ↦
    ?_).trans_eq (by simp))
  have hch : (n - 1).choose j ≤ n ^ j := (by simpa [hn_eq] using choose_le_succ_pow (n - 1) j)
  exact ((Nat.mul_le_mul_right _ hch).trans_eq (Nat.mul_pow n (K - 1) j).symm).trans
    (Nat.pow_le_pow_right (Nat.mul_pos hn (by omega)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
theorem switchingPenalty_le {a : ℝ} (ha : 1 < a) {K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (S : ℕ) :
    switchingPenalty a K n S ≤
      Real.logb a K + Real.logb a (S + 1) + (S : ℝ) * Real.logb a ((n : ℝ) * (K - 1 : ℕ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < (S : ℝ) + 1 := (by positivity)
  have hC : (0 : ℝ) < ((admissiblePaths K n S).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (admissiblePaths_nonempty (by omega) n S))
  have hle : ((admissiblePaths K n S).card : ℝ) ≤
    (K : ℝ) * (((S : ℝ) + 1) * ((n : ℝ) * (K - 1 : ℕ)) ^ S) := by
    exact_mod_cast card_admissiblePaths_le hK hn S
  have hnK : (0 : ℝ) < (n : ℝ) * (K - 1 : ℕ) :=
    mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (by omega))
  rw [add_assoc, ← Real.logb_pow, ← Real.logb_mul hS_pos.ne' (by positivity),
    ← Real.logb_mul hK_pos.ne' (by positivity)]; exact (Real.logb_le_logb ha hC (by
      positivity)).mpr hle
theorem tendsto_switchingPenalty_div_atTop {a : ℝ} (ha : 1 < a) {K : ℕ} (hK : 2 ≤ K) {S : ℕ → ℕ}
    (hS : Filter.Tendsto (fun n : ℕ ↦ (S n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0))
      :
    Filter.Tendsto (fun n : ℕ ↦ switchingPenalty a K n (S n) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hloga : 0 < Real.log a := Real.log_pos ha
  have he4 : Real.exp 1 ≤ 4 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have h2 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 :=
      (by rw [← Real.exp_add]; norm_num)
    have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hSn : Filter.Tendsto (fun n : ℕ ↦ (S n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
        (he4.trans (Nat.ofNat_le_cast.mpr hn))
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog1)
      (Nat.cast_nonneg _)
  let U : ℕ → ℝ :=
    fun n ↦ Real.logb a K * ((n : ℝ)⁻¹) + ((Real.log a)⁻¹ + Real.logb a (K - 1 : ℕ)) *
    ((S n : ℝ) / (n : ℝ)) + (Real.log a)⁻¹ * ((S n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
  have hU : Filter.Tendsto U Filter.atTop (nhds 0) := by
    have h1 := tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R
      := ℝ)))
      (a := Real.logb a K)
    simpa [U] using (h1.add (tendsto_const_nhds.mul hSn (a :=
      (Real.log a)⁻¹ + Real.logb a (K - 1 : ℕ)))).add
      (tendsto_const_nhds.mul hS (a := (Real.log a)⁻¹))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Filter.Eventually.of_forall fun n ↦
    div_nonneg (Real.logb_nonneg ha (Nat.one_le_cast.mpr (Finset.card_pos.mpr
      (admissiblePaths_nonempty (by omega) n (S n))))) (Nat.cast_nonneg _)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK1_pos : (0 : ℝ) < (K - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hlogS : Real.logb a (S n + 1) ≤ (Real.log a)⁻¹ * (S n : ℝ) := by
    rw [Real.logb, div_eq_inv_mul]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hloga.le)
    rw [Real.log_le_iff_le_exp (by positivity)]; exact Real.add_one_le_exp (S n : ℝ)
  have hlog_nK : Real.logb a ((n : ℝ) * (K - 1 : ℕ)) = (Real.log a)⁻¹ * Real.log (n : ℝ) +
      Real.logb a (K - 1 : ℕ) := by
        rw [Real.logb_mul hn_pos.ne' hK1_pos.ne']; simp [Real.logb, div_eq_inv_mul]
  have hpen := switchingPenalty_le ha hK hn (S n); rw [div_le_iff₀ hn_pos]
  have hEq : U n * (n : ℝ) =
    Real.logb a K + (Real.log a)⁻¹ * (S n : ℝ) + (S n : ℝ) * ((Real.log a)⁻¹ *
      Real.log (n : ℝ) + Real.logb a (K - 1 : ℕ)) := by
        dsimp only [U]; field_simp [hn_pos.ne']; ring
  rw [hlog_nK] at hpen; linarith
/-- Symmetric base-$a$ channel capacity $C(W_k) = 1 - h_k$ (`main_arXiv_v2.tex:266`). -/
@[expose] def channelCapacity (h : Fin K → ℝ) (k : Fin K) : ℝ := 1 - h k
theorem channelCapacity_def (h : Fin K → ℝ) (k : Fin K) : channelCapacity h k = 1 - h k := rfl
/-- Worst-case single-symbol conditional entropy $\bar{h} = \max_{1 \le k \le K} h_k$
(`main_arXiv_v2.tex:264`). -/
@[expose] def maxCondEntropy [NeZero K] (h : Fin K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty h
/-- Minimum constituent channel capacity $\min_{1 \le k \le K} C(W_k)$ (`main_arXiv_v2.tex:268`). -/
@[expose] def minChannelCapacity [NeZero K] (h : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (channelCapacity h)
theorem minChannelCapacity_def [NeZero K] (h : Fin K → ℝ) :
    minChannelCapacity h = Finset.univ.inf' Finset.univ_nonempty (channelCapacity h) := rfl
theorem le_maxCondEntropy [NeZero K] (h : Fin K → ℝ) (k : Fin K) : h k ≤ maxCondEntropy h :=
  Finset.le_sup' h (Finset.mem_univ k)
theorem one_sub_maxCondEntropy_eq_minChannelCapacity [NeZero K] (h : Fin K → ℝ) :
    1 - maxCondEntropy h = minChannelCapacity h := by
  refine le_antisymm (by rw [minChannelCapacity,
    Finset.le_inf'_iff]; intro k _; dsimp [channelCapacity]
                         linarith [le_maxCondEntropy h k]) ?_
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h
  have hle : minChannelCapacity h ≤ 1 - h k :=
    Finset.inf'_le (channelCapacity h) (Finset.mem_univ k)
  unfold maxCondEntropy; linarith
theorem mul_rpow_selfInfo_eq_rpow_one_sub {a : ℝ} (ha : 1 < a) (p : A → ℝ) (t : ℝ) {e : A}
    (hpe : 0 < p e) : p e * a ^ (t * selfInfo a p e) = (p e) ^ (1 - t) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have h1 : a ^ (t * selfInfo a p e) = (p e) ^ (-t) := by
    rw [selfInfo_def, mul_neg, mul_comm t, Real.rpow_neg ha0.le, Real.rpow_mul ha0.le,
      Real.rpow_logb ha0 ha.ne' hpe, Real.rpow_neg hpe.le]
  rw [h1, sub_eq_add_neg, Real.rpow_add hpe 1 (-t), Real.rpow_one]
theorem sum_rpow_one_sub_le_card_rpow [Fintype A] [Nonempty A] {p : A → ℝ} (hp0 : ∀ e, 0 ≤ p e)
    (hp1 : (∑ e : A, p e) = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ e : A, (p e) ^ (1 - t)) ≤ (Fintype.card A : ℝ) ^ t := by
  set a : ℝ := (Fintype.card A : ℝ); have ha_pos : 0 < a := Nat.cast_pos.mpr Fintype.card_pos
  have hat : (a⁻¹) ^ t * a ^ t = 1 := by
    rw [← Real.mul_rpow (inv_nonneg.mpr ha_pos.le) ha_pos.le, inv_mul_cancel₀ ha_pos.ne',
      Real.one_rpow]
  refine (Finset.sum_le_sum (g :=
    fun e ↦ ((1 - t) * p e + t * a⁻¹) * a ^ t) fun e _ ↦ ?_).trans_eq ?_
  · have hy := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht1) ht0 (hp0 e)
      (inv_nonneg.mpr ha_pos.le) (sub_add_cancel 1 t)
    exact (show (p e) ^ (1 - t) =
      ((p e) ^ (1 - t) * (a⁻¹) ^ t) * a ^ t by rw [mul_assoc, hat, mul_one]).trans_le
      (mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg ha_pos.le t))
  · rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hp1]; dsimp only [a]; field_simp [ha_pos.ne']; ring
theorem expect_sum_rpow_one_sub_le_card_rpow [Fintype R] [Fintype A] [Nonempty A] {q : R → ℝ}
    (hq0 : ∀ r, 0 ≤ q r) (hq1 : (∑ r : R, q r) = 1) {pk : R → A → ℝ} (hp0 : ∀ r e, 0 ≤ pk r e)
    (hp1 : ∀ r, (∑ e : A, pk r e) = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ r : R, q r * ∑ e : A, (pk r e) ^ (1 - t)) ≤ (Fintype.card A : ℝ) ^ t :=
  (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
    (sum_rpow_one_sub_le_card_rpow (hp0 r) (hp1 r) ht0 ht1) (hq0 r)).trans_eq
    (by rw [← Finset.sum_mul, hq1, one_mul])
/-- Single-symbol conditional correction entropy $h_k = \mathbb{E}[-\log_a p_k(E \mid R)]$ under
uniform input (`main_arXiv_v2.tex:264`). -/
@[expose] def singleSymbolEntropy [Fintype R] [Fintype A] (a : ℝ) (q : Fin K → R → ℝ)
    (p : Fin K → R → A → ℝ) (k : Fin K) : ℝ :=
      ∑ r : R, ∑ e : A, q k r * p k r e * selfInfo a (p k r) e
theorem singleSymbolEntropy_def [Fintype R] [Fintype A] (a : ℝ) (q : Fin K → R → ℝ)
    (p : Fin K → R → A → ℝ) (k : Fin K) :
    singleSymbolEntropy a q p k = ∑ r : R, ∑ e : A, q k r * p k r e * selfInfo a (p k r) e := rfl
theorem selfInfo_nonneg [Fintype A] {a : ℝ} (ha : 1 < a) {p : A → ℝ} (hp0 : ∀ e, 0 ≤ p e)
    (hp1 : (∑ e : A, p e) ≤ 1) (e : A) : 0 ≤ selfInfo a p e := by
  rw [selfInfo_def, neg_nonneg, Real.logb]; rcases eq_or_lt_of_le (hp0 e) with h0 | hpos
  · simp [← h0]
  · exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos.le ((Finset.single_le_sum (fun u _ ↦
      hp0 u) (Finset.mem_univ e)).trans hp1)) (Real.log_pos ha).le
private lemma exp_le_quad_exp {u : ℝ} (hu : 0 ≤ u) : Real.exp u ≤ 1 + u + u ^ 2 * Real.exp u := by
  by_cases hu1 : u ≤ 1
  · have hhalf : 0 ≤ 1 - u / 2 := (by linarith)
    have h1 : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(u / 2))
    have h2 : (1 - u / 2) * Real.exp (u / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)
    have hsq := pow_le_pow_left₀ (mul_nonneg hhalf (Real.exp_pos _).le) h2 2
    have hsplit : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (1 - u + u ^ 2 / 4) * Real.exp u ≤ 1 := by
      linarith [show ((1 - u / 2) * Real.exp (u / 2)) ^ 2 = (1 - u + u ^ 2 / 4) * Real.exp u by
        rw [hsplit]; ring]
    have h4 : Real.exp u - 1 ≤ u * Real.exp u := (by nlinarith [Real.exp_pos u])
    nlinarith [mul_le_mul_of_nonneg_left h4 hu]
  · push Not at hu1; nlinarith [Real.exp_pos u, show 1 ≤ u ^ 2 by nlinarith]
private lemma exp_mul_le_quad_exp_half {t w : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) (hw : 0 ≤ w) :
    Real.exp (t * w) ≤ 1 + t * w + 64 * t ^ 2 * Real.exp (w / 2) := by
  have h1 := exp_le_quad_exp (mul_nonneg ht0 hw)
  have h2 := pow_le_pow_left₀ (by positivity)
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (w / 8))) 2
  have h2' : (w / 4) ^ 2 ≤ 4 * Real.exp (w / 4) := by
    linarith [show (Real.exp (w / 8)) ^ 2 = Real.exp (w / 4) by rw [sq, ← Real.exp_add]; ring_nf]
  have h3 : Real.exp (t * w) ≤ Real.exp (w / 4) := Real.exp_le_exp.mpr (by nlinarith)
  have h4 : Real.exp (w / 4) * Real.exp (w / 4) = Real.exp (w / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul h2' h3 (Real.exp_pos _).le (by positivity))
    (show 0 ≤ 16 * t ^ 2 by positivity)
  linarith [show (16 * t ^ 2) * ((w / 4) ^ 2 * Real.exp (t * w)) = (t * w) ^ 2 * Real.exp (t * w) by
    ring, show (16 * t ^ 2) * (4 * Real.exp (w / 4) * Real.exp (w / 4)) = 64 * t ^ 2 * Real.exp (w /
    2) by rw [← h4]; ring]
/-- Quadratic cumulant-generating-function envelope constant $64 \sqrt{a} / \ln a$. -/
@[expose] def cgfQuadCoeff (a : ℝ) : ℝ := 64 * a ^ (1 / 2 : ℝ) / Real.log a
/-- Chernoff tilt parameter $\min(1/4, \delta / (2 C_{\mathrm{cgf}}(a)))$. -/
@[expose] def swChernoffParam (a δ : ℝ) : ℝ := min (1 / 4) (δ / (2 * cgfQuadCoeff a))
/-- Base-$a$ Chernoff error exponent for deviation $\delta$. -/
@[expose] def swChernoffExp (a δ : ℝ) : ℝ := swChernoffParam a δ * δ / 2
theorem swChernoffExp_pos {a δ : ℝ} (ha : 1 < a) (hδ : 0 < δ) : 0 < swChernoffExp a δ := by
  have ha0 : 0 < a := zero_lt_one.trans ha; have hloga : 0 < Real.log a := Real.log_pos ha
  have hC : 0 < cgfQuadCoeff a := (by unfold cgfQuadCoeff; positivity)
  unfold swChernoffExp swChernoffParam; positivity
/-- Path-conditioned tail probability $\mathbb{P}_{s^n}\{n^{-1} \log_a G_{Q^{\mathrm{sw}}} >
\theta\}$. -/
@[expose] def switchingRankTailProb [Fintype R] [Fintype A] (a : ℝ) (q : Fin K → R → ℝ)
    (p : Fin K → R → A → ℝ) (S : ℕ) (s : Fin n → Fin K) (threshold : ℝ) : ℝ :=
  ∑ r : Fin n → R, ∑ e : Fin n → A, pathJointProb q p s r e *
    if threshold < Real.logb a (queryRank (switchingMixture p S r) e) / (n : ℝ) then 1 else 0
theorem switchingRankTailProb_le_rpow_neg [Fintype R] [Fintype A] (ha : 1 < (Fintype.card A : ℝ))
    {q : Fin K → R → ℝ} (hq0 : ∀ k r, 0 ≤ q k r) (hq1 : ∀ k, (∑ r : R, q k r) = 1)
    {p : Fin K → R → A → ℝ} (hp0 : ∀ k r e, 0 ≤ p k r e) (hp1 : ∀ k r, (∑ e : A, p k r e) = 1)
    (hn : 1 ≤ n) {S : ℕ} {s : Fin n → Fin K} (hs : s ∈ admissiblePaths K n S) {hbar ε : ℝ}
    (hhbar : ∀ k, singleSymbolEntropy (Fintype.card A : ℝ) q p k ≤ hbar) (hε : 0 < ε)
    (hpen : switchingPenalty (Fintype.card A : ℝ) K n S / (n : ℝ) ≤ ε / 2) :
    switchingRankTailProb (Fintype.card A : ℝ) q p S s (hbar + ε) ≤
      (Fintype.card A : ℝ) ^ (-swChernoffExp (Fintype.card A : ℝ) (ε / 2) * (n : ℝ)) := by
  set a : ℝ := (Fintype.card A : ℝ); set δ : ℝ := ε / 2; set t : ℝ := swChernoffParam a δ
  have ha0 : 0 < a := zero_lt_one.trans ha; have hloga : 0 < Real.log a := Real.log_pos ha
  have : Nonempty A := Fintype.card_pos_iff.mp (Nat.cast_pos.mp ha0); have hδ : 0 < δ := half_pos hε
  have hC : 0 < cgfQuadCoeff a := (by unfold cgfQuadCoeff; positivity)
  have ht0 : 0 ≤ t := (by unfold t swChernoffParam; positivity); have ht1 : t ≤ 1 / 4 :=
    min_le_left _ _
  have htC : cgfQuadCoeff a * t ^ 2 ≤ t * δ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (show t ≤ δ / (2 * cgfQuadCoeff a) from min_le_right _ _)
      (mul_nonneg hC.le ht0)
    linarith [show (cgfQuadCoeff a * t) * (δ / (2 * cgfQuadCoeff a)) = t * δ / 2 by field_simp,
      show (cgfQuadCoeff a * t) * t = cgfQuadCoeff a * t ^ 2 by ring]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep1 : switchingRankTailProb a q p S s (hbar + ε) ≤ a ^ (-(n : ℝ) * (t * (hbar + δ))) *
      ∏ i : Fin n, ∑ r₀ : R, ∑ e₀ : A,
        q (s i) r₀ * p (s i) r₀ e₀ * a ^ (t * selfInfo a (p (s i) r₀) e₀) := by
    rw [← sum_pathJointProb_mul_prod q p s (fun i r₀ e₀ ↦ a ^ (t * selfInfo a (p (s i) r₀) e₀))]
    unfold switchingRankTailProb; simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
    have hJ := pathJointProb_nonneg s (fun k i ↦ hq0 k (r i)) (fun k i ↦ hp0 k (r i) (e i))
    by_cases hgt : hbar + ε < Real.logb a (queryRank (switchingMixture p S r) e) / (n : ℝ)
    · by_cases hzero : ∃ i : Fin n, p (s i) (r i) (e i) = 0
      · obtain ⟨i, hi⟩ := hzero
        have hP0 : pathPosterior p s r e = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
        simp [pathJointProb, hP0]
      · push Not at hzero
        have hp_pos : ∀ i : Fin n, 0 < p (s i) (r i) (e i) :=
          fun i ↦ lt_of_le_of_ne (hp0 (s i) (r i) (e i)) (Ne.symm (hzero i))
        have hle := div_le_div_of_nonneg_right (logb_queryRank_switchingMixture_le ha hs
          (fun k i u ↦ hp0 k (r i) u) (fun k i ↦ hp1 k (r i)) hp_pos) hn_pos.le
        rw [add_div] at hle
        have h1 : hbar + δ < (∑ i : Fin n, selfInfo a (p (s i) (r i)) (e i)) / (n : ℝ) := by
          dsimp only [δ] at hpen ⊢; linarith
        have hZ' := ((lt_div_iff₀ hn_pos).mp h1).le
        have hrpow : (1 : ℝ) ≤ a ^ (-(n : ℝ) * (t * (hbar + δ))) *
            ∏ i : Fin n, a ^ (t * selfInfo a (p (s i) (r i)) (e i)) := by
          rw [← Real.rpow_sum_of_pos ha0, ← Finset.mul_sum, ← Real.rpow_add ha0]
          exact Real.one_le_rpow ha.le (by nlinarith)
        simpa [hgt, ← mul_assoc,
          mul_comm (pathJointProb q p s r e)] using mul_le_mul_of_nonneg_left hrpow hJ
    · simp only [hgt, ↓reduceIte, mul_zero]; positivity
  refine hstep1.trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg
    fun r₀ _ ↦ Finset.sum_nonneg fun e₀ _ ↦ mul_nonneg (mul_nonneg (hq0 (s i) r₀) (hp0 (s i) r₀ e₀))
    (Real.rpow_nonneg ha0.le _)) (g := fun _ ↦ a ^ (t * hbar + cgfQuadCoeff a * t ^ 2)) fun i _ ↦
    ?_) (by positivity)).trans ?_)
  · set k := s i
    have hsum_le : (∑ r : R, ∑ e : A, q k r * p k r e * a ^ (t * selfInfo a (p k r) e)) ≤ ∑ r : R,
        ∑ e : A, (q k r * p k r e + (t * Real.log a) * (q k r * p k r e * selfInfo a (p k r) e) +
          64 * t ^ 2 * (q k r * (p k r e) ^ (1 - (1 / 2 : ℝ)))) :=
      Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun e _ ↦ by
        rcases eq_or_lt_of_le (hp0 k r e) with h0 | hpos
        · rw [← h0, Real.zero_rpow (by norm_num)]; ring_nf; rfl
        · set w : ℝ := Real.log a * selfInfo a (p k r) e
          have hw : 0 ≤ w := mul_nonneg hloga.le (selfInfo_nonneg ha (hp0 k r) (hp1 k r).le e)
          have hexp1 : a ^ (t * selfInfo a (p k r) e) = Real.exp (t * w) := by
            rw [Real.rpow_def_of_pos ha0]; congr 1; ring
          have hexp2 : p k r e * Real.exp (w / 2) = (p k r e) ^ (1 - (1 / 2 : ℝ)) := by
            rw [← mul_rpow_selfInfo_eq_rpow_one_sub ha (p k r) (1 / 2) hpos,
              Real.rpow_def_of_pos ha0]
            congr 2; ring
          have hbd := mul_le_mul_of_nonneg_left (exp_mul_le_quad_exp_half ht0 ht1 hw)
            (mul_nonneg (hq0 k r) hpos.le)
          have h64 : q k r * p k r e * (64 * t ^ 2 * Real.exp (w / 2)) =
              64 * t ^ 2 * (q k r * (p k r e) ^ (1 - (1 / 2 : ℝ))) := by rw [← hexp2]; ring
          rw [← hexp1] at hbd; dsimp [w] at hbd; linarith
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp1, mul_one, hq1] at hsum_le
    have hmom := expect_sum_rpow_one_sub_le_card_rpow (hq0 k) (hq1 k) (hp0 k) (hp1 k)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left (hhbar k) (mul_nonneg ht0 hloga.le)
    have h2 := Real.add_one_le_exp ((t * Real.log a) * hbar + 64 * t ^ 2 * a ^ (1 / 2 : ℝ))
    have h3 : Real.exp ((t * Real.log a) * hbar + 64 * t ^ 2 * a ^ (1 / 2 : ℝ)) =
        a ^ (t * hbar + cgfQuadCoeff a * t ^ 2) := by
      conv_rhs => rw [Real.rpow_def_of_pos ha0]
      rw [cgfQuadCoeff]; congr 1; field_simp [hloga.ne']
    unfold singleSymbolEntropy at h1; nlinarith
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]
    refine Real.rpow_le_rpow_of_exponent_le ha.le ?_; unfold swChernoffExp; nlinarith
theorem tendsto_card_admissiblePaths_mul_rpow_neg_zero {a : ℝ} (ha : 1 < a) {K : ℕ} (hK : 0 < K)
    {S : ℕ → ℕ} (hpen : Filter.Tendsto (fun n : ℕ ↦ switchingPenalty a K n (S n) / (n : ℝ))
      Filter.atTop (nhds 0)) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ ((admissiblePaths K n (S n)).card : ℝ) * a ^ (-c * (n : ℝ)))
      Filter.atTop (nhds 0) := by
  have ha0 : 0 < a := zero_lt_one.trans ha; have hloga : 0 < Real.log a := Real.log_pos ha
  let U : ℕ → ℝ := fun n ↦ (c / 2 * Real.log a)⁻¹ * (n : ℝ)⁻¹
  have hU : Filter.Tendsto U Filter.atTop (nhds 0) := by
    simpa [U] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    hpen.eventually (ge_mem_nhds (show (0 : ℝ) < c / 2 by linarith))] with n hn hlt_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hC : (0 : ℝ) < ((admissiblePaths K n (S n)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (admissiblePaths_nonempty hK n (S n)))
  have hpen_le : switchingPenalty a K n (S n) ≤ (c / 2) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hlt_n
  have hrpow : ((admissiblePaths K n (S n)).card : ℝ) * a ^ (-c * (n : ℝ)) ≤
    a ^ (-(c / 2) * (n : ℝ)) := by
    rw [← Real.rpow_logb ha0 ha.ne' hC, ← switchingPenalty, ← Real.rpow_add ha0]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  refine hrpow.trans ?_
  rw [Real.rpow_def_of_pos ha0, show Real.log a * (-(c / 2) * (n : ℝ)) =
    -((c / 2 * Real.log a) * (n : ℝ)) by ring, Real.exp_neg]
  have hinv := inv_anti₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp ((c / 2 * Real.log a) * (n : ℝ)))); rwa [mul_inv] at hinv
theorem tendsto_sup_switching_queryRank_tail_zero [Fintype R] [Fintype A]
    (ha : 1 < (Fintype.card A : ℝ)) {K : ℕ} [NeZero K] (hK : 2 ≤ K) {q : Fin K → R → ℝ}
    (hq0 : ∀ k r, 0 ≤ q k r) (hq1 : ∀ k, (∑ r : R, q k r) = 1) {p : Fin K → R → A → ℝ}
    (hp0 : ∀ k r e, 0 ≤ p k r e) (hp1 : ∀ k r, (∑ e : A, p k r e) = 1) {S : ℕ → ℕ}
    (hS : Filter.Tendsto (fun n : ℕ ↦ (S n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ (admissiblePaths K n (S n)).sup'
        (admissiblePaths_nonempty (NeZero.pos K) n (S n)) (fun s ↦ switchingRankTailProb
          (Fintype.card A : ℝ) q p (S n) s (maxCondEntropy (singleSymbolEntropy
            (Fintype.card A : ℝ) q p) + ε))) Filter.atTop (nhds 0) := by
  set a : ℝ := (Fintype.card A : ℝ); have hpen := tendsto_switchingPenalty_div_atTop ha hK hS
  have hlim := tendsto_card_admissiblePaths_mul_rpow_neg_zero ha (NeZero.pos K) hpen
    (swChernoffExp_pos ha (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun n ↦ ?_) ?_
  · obtain ⟨s, hs⟩ := admissiblePaths_nonempty (NeZero.pos K) n (S n)
    exact (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (pathJointProb_nonneg
      s (fun k i ↦ hq0 k (r i)) (fun k i ↦ hp0 k (r i) (e i))) (by positivity)).trans
      (Finset.le_sup' (fun s' ↦ switchingRankTailProb a q p (S n) s' _) hs)
  · filter_upwards [Filter.eventually_ge_atTop 1,
    hpen.eventually (ge_mem_nhds (half_pos hε))] with n hn hpen_n
    rw [Finset.sup'_le_iff]; intro s hs
    exact (switchingRankTailProb_le_rpow_neg ha hq0 hq1 hp0 hp1 hn hs
      (le_maxCondEntropy (singleSymbolEntropy a q p)) hε hpen_n).trans
      (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨s, hs⟩)))
theorem exists_codebook_max_path_error_le {C : Type*} {𝒞 : Finset C} (h𝒞 : 𝒞.Nonempty) {S : ℕ}
    {Perr : (Fin n → Fin K) → C → ℝ} (hP0 : ∀ s ∈ admissiblePaths K n S, ∀ c ∈ 𝒞, 0 ≤ Perr s c)
    {eBar : ℝ} (hEns : ∀ s ∈ admissiblePaths K n S, (∑ c ∈ 𝒞, Perr s c) / (𝒞.card : ℝ) ≤ eBar) :
    ∃ c0 ∈ 𝒞, (∑ s ∈ admissiblePaths K n S, Perr s c0) ≤ ((admissiblePaths K n S).card : ℝ) * eBar ∧
      ∀ s ∈ admissiblePaths K n S, Perr s c0 ≤ ((admissiblePaths K n S).card : ℝ) * eBar := by
  have hC : (0 : ℝ) < (𝒞.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h𝒞)
  obtain ⟨c0, hc0, hmin⟩ :=
    Finset.exists_min_image 𝒞 (fun c ↦ ∑ s ∈ admissiblePaths K n S, Perr s c) h𝒞
  have hsum_le : (∑ s ∈ admissiblePaths K n S, Perr s c0) ≤
    ((admissiblePaths K n S).card : ℝ) * eBar :=
    le_of_mul_le_mul_left (by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine ((Finset.sum_le_sum fun c hc ↦ hmin c hc).trans_eq Finset.sum_comm).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (𝒞.card : ℝ) * eBar) fun s hs ↦ ?_).trans_eq ?_)
      · rw [mul_comm (𝒞.card : ℝ)]; exact (div_le_iff₀ hC).mp (hEns s hs)
      · rw [Finset.sum_const, nsmul_eq_mul]; ring) hC
  exact ⟨c0, hc0, hsum_le,
    fun s hs ↦ (Finset.single_le_sum (fun s' hs' ↦ hP0 s' hs' c0 hc0) hs).trans hsum_le⟩
/-- Ensemble-averaged GRANDAB decoding-error probability along state path `s` under
`switchingMixture p S` (`main_arXiv_v2.tex:274, 296`). -/
@[expose] def pathEnsembleError [Fintype R] [Fintype A] (M τ : ℕ) (q : Fin K → R → ℝ)
    (p : Fin K → R → A → ℝ) (S : ℕ) (s : Fin n → Fin K) : ℝ :=
  ∑ r : Fin n → R,
    pathObsProb q s r * condEnsembleError M τ (switchingMixture p S r) (pathPosterior p s r)
theorem pathEnsembleError_def [Fintype R] [Fintype A] (M τ : ℕ) (q : Fin K → R → ℝ)
    (p : Fin K → R → A → ℝ) (S : ℕ) (s : Fin n → Fin K) :
    pathEnsembleError M τ q p S s = ∑ r : Fin n → R,
      pathObsProb q s r * condEnsembleError M τ (switchingMixture p S r) (pathPosterior p s r) :=
        rfl
/-- Deterministic-codebook GRANDAB decoding-error probability along state path `s` under
`switchingMixture p S` (`main_arXiv_v2.tex:274, 300`). -/
@[expose] def pathCodebookError [AddCommGroup A] [DecidableEq A] [Fintype R] [Fintype A] (M τ : ℕ)
    (h_ref : (Fin n → R) → (Fin n → A)) (q : Fin K → R → ℝ) (p : Fin K → R → A → ℝ) (S : ℕ)
    (s : Fin n → Fin K) (C : Finset (Fin n → A)) : ℝ :=
  ∑ r : Fin n → R, pathObsProb q s r *
    condCodebookError M τ h_ref r (switchingMixture p S r) (pathPosterior p s r) C
theorem pathCodebookError_nonneg [AddCommGroup A] [DecidableEq A] [Fintype R] [Fintype A] (M τ : ℕ)
    (h_ref : (Fin n → R) → (Fin n → A)) {q : Fin K → R → ℝ} (hq0 : ∀ k r, 0 ≤ q k r)
    {p : Fin K → R → A → ℝ} (hp0 : ∀ k r e, 0 ≤ p k r e) (S : ℕ) (s : Fin n → Fin K)
    (C : Finset (Fin n → A)) : 0 ≤ pathCodebookError M τ h_ref q p S s C :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg (pathObsProb_nonneg s fun k i ↦ hq0 k (r i))
    (condCodebookError_nonneg M τ h_ref r _ (fun _ ↦ pathPosterior_nonneg s fun k i ↦ hp0 k (r i)
      _) C)
theorem codebookEnsembleAvg_pathCodebookError_eq [AddCommGroup A] [DecidableEq A] [Fintype R]
    [Fintype A] {M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ Fintype.card A ^ n) (τ : ℕ)
    (h_ref : (Fin n → R) → (Fin n → A)) (q : Fin K → R → ℝ) (p : Fin K → R → A → ℝ) (S : ℕ)
    (s : Fin n → Fin K) :
    codebookEnsembleAvg M (pathCodebookError M τ h_ref q p S s) =
      pathEnsembleError M τ q p S s := by
  rw [codebookEnsembleAvg_def]; unfold pathCodebookError pathEnsembleError
  rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum, mul_div_assoc]; exact congrArg (pathObsProb q s r * ·)
    (codebookEnsembleAvg_condCodebookError_eq hM1 hMN h_ref r (switchingMixture p S r)
      (pathPosterior p s r) τ)
theorem sup_pathEnsembleError_le [Fintype R] [Fintype A] (ha : 2 ≤ Fintype.card A) {K n : ℕ}
    [NeZero K] (hn : 1 ≤ n) {q : Fin K → R → ℝ} (hq0 : ∀ k r, 0 ≤ q k r)
    (hq1 : ∀ k, (∑ r : R, q k r) = 1) {p : Fin K → R → A → ℝ} (hp0 : ∀ k r e, 0 ≤ p k r e)
    (hp1 : ∀ k r, (∑ e : A, p k r e) = 1) {S : ℕ} {rate ε : ℝ} (hR0 : 0 ≤ rate)
    (hR_le : rate ≤ 1) (hε : 0 < ε)
    (hpen : switchingPenalty (Fintype.card A : ℝ) K n S / (n : ℝ) ≤ ε / 2) :
    (admissiblePaths K n S).sup' (admissiblePaths_nonempty (NeZero.pos K) n S)
        (pathEnsembleError (codebookSize (Fintype.card A) n rate)
          (queryBudget (Fintype.card A) n (maxCondEntropy (singleSymbolEntropy (Fintype.card A : ℝ)
            q p) + ε)) q p S) ≤
      (Fintype.card A : ℝ) ^ (-swChernoffExp (Fintype.card A : ℝ) (ε / 2) * (n : ℝ)) +
        2 * (Fintype.card A : ℝ) ^ (-(1 - rate - (maxCondEntropy (singleSymbolEntropy
          (Fintype.card A : ℝ) q p) + ε)) * (n : ℝ)) := by
  set a : ℝ := (Fintype.card A : ℝ); have ha1 : 1 < a := Nat.one_lt_cast.mpr ha
  have ha0 : 0 < a := zero_lt_one.trans ha1; set γ : ℝ :=
    maxCondEntropy (singleSymbolEntropy a q p) + ε
  have hcardW : Fintype.card (Fin n → A) = Fintype.card A ^ n := by simp
  have hN : 2 ≤ Fintype.card (Fin n → A) := by
    rw [hcardW]; exact (Nat.pow_le_pow_right (by omega) hn).trans (Nat.pow_le_pow_left ha n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM1 := one_le_codebookSize (n := n) (by omega : 1 ≤ Fintype.card A) hR0
  have hMN := codebookSize_le_pow (n := n) (by omega : 1 ≤ Fintype.card A) hR_le
  have hMN' : codebookSize (Fintype.card A) n rate ≤ Fintype.card (Fin n → A) := by simpa using hMN
  rw [Finset.sup'_le_iff]; intro s' hs'; set τ := queryBudget (Fintype.card A) n γ
  set c := falseAcceptCollisionBound (Fintype.card A) n (codebookSize (Fintype.card A) n rate) τ
  have h1 : pathEnsembleError (codebookSize (Fintype.card A) n rate) τ q p S s' ≤
      switchingRankTailProb a q p S s' γ + c := by
    refine (Finset.sum_le_sum (g := fun r ↦ pathObsProb q s' r * ((∑ e : Fin n → A,
      pathPosterior p s' r e * if γ < Real.logb a (queryRank (switchingMixture p S r) e) /
        (n : ℝ) then 1 else 0) + c)) fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (pathObsProb_nonneg
      s' fun k i ↦ hq0 k (r i))).trans_eq ?_
    · have hab := condEnsembleError_le_abandonProb_add (τ := τ) hN hM1 hMN' (switchingMixture p S r)
        (fun e ↦ pathPosterior_nonneg s' fun k i ↦ hp0 k (r i) (e i))
        (sum_pathPosterior_eq_one s' fun k i ↦ hp1 k (r i)).le
      rw [hcardW, ← falseAcceptCollisionBound_def] at hab
      refine hab.trans (add_le_add_left (Finset.sum_le_sum (g := fun e ↦ pathPosterior p s' r e *
        if γ < Real.logb a (queryRank (switchingMixture p S r) e) / (n : ℝ) then 1 else 0)
        fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (pathPosterior_nonneg s' fun k i ↦ hp0 k (r i) (e
          i))) c)
      split_ifs with hlt1 hlt2
      · exact le_rfl
      · exact (hlt2 ((lt_div_iff₀ hn_pos).mpr
          (by simpa [mul_comm] using mul_lt_logb_of_queryBudget_lt ha hlt1))).elim
      · exact zero_le_one
      · exact le_rfl
    · unfold switchingRankTailProb pathJointProb
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]
      rw [← Finset.sum_mul, sum_pathObsProb_eq_one s' hq1, one_mul]
  have h2 := switchingRankTailProb_le_rpow_neg ha1 hq0 hq1 hp0 hp1 hn hs'
    (le_maxCondEntropy (singleSymbolEntropy a q p)) hε hpen
  have h3 := falseAcceptCollisionBound_le_two_mul_rpow_pow ha hn rate γ
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le, show (rate + γ - 1) * (n : ℝ) =
    -(1 - rate - γ) * (n : ℝ) by ring] at h3
  exact h1.trans (add_le_add h2 h3)
theorem exists_codebook_seq_sup_pathCodebookError_tendsto_zero [AddCommGroup A] [DecidableEq A]
    [Fintype R] [Fintype A] (ha : 2 ≤ Fintype.card A) {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    (h_ref : ∀ n : ℕ, (Fin n → R) → (Fin n → A)) {q : Fin K → R → ℝ} (hq0 : ∀ k r, 0 ≤ q k r)
    (hq1 : ∀ k, (∑ r : R, q k r) = 1) {p : Fin K → R → A → ℝ} (hp0 : ∀ k r e, 0 ≤ p k r e)
    (hp1 : ∀ k r, (∑ e : A, p k r e) = 1) {S : ℕ → ℕ}
    (hS : Filter.Tendsto (fun n : ℕ ↦ (S n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0)) {rate : ℝ} (hR0 : 0 ≤ rate) (hR : rate < 1 - maxCondEntropy
    (singleSymbolEntropy (Fintype.card A : ℝ) q p)) : ∃ (γ : ℝ) (C : ∀ n : ℕ, Finset (Fin n → A)),
    maxCondEntropy (singleSymbolEntropy (Fintype.card A : ℝ) q p) < γ ∧ rate + γ < 1 ∧ (∀ n : ℕ, C n
    ∈ allCodebooks (Fin n → A) (codebookSize (Fintype.card A) n rate)) ∧ Filter.Tendsto (fun n : ℕ ↦
    (admissiblePaths K n (S n)).sup' (admissiblePaths_nonempty (NeZero.pos K) n (S n)) (fun s ↦
    pathCodebookError (codebookSize (Fintype.card A) n rate) (queryBudget (Fintype.card A) n γ)
    (h_ref n) q p (S n) s (C n))) Filter.atTop (nhds 0) := by
  set a : ℝ := (Fintype.card A : ℝ); have ha1 : 1 < a := Nat.one_lt_cast.mpr ha
  set hbar := maxCondEntropy (singleSymbolEntropy a q p)
  have hhbar0 : 0 ≤ hbar := (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg
    (mul_nonneg (hq0 ⟨0, NeZero.pos K⟩ r) (hp0 ⟨0, NeZero.pos K⟩ r e)) (selfInfo_nonneg ha1 (hp0 ⟨0,
    NeZero.pos K⟩ r) (hp1 ⟨0, NeZero.pos K⟩ r).le e)).trans (le_maxCondEntropy (singleSymbolEntropy
    a q p) ⟨0, NeZero.pos K⟩)
  set ε : ℝ := (1 - hbar - rate) / 3; set γ : ℝ := hbar + ε
  have hε : 0 < ε := (by unfold ε; linarith); have hRγ : rate + γ < 1 := (by unfold γ ε; linarith)
  have hM1 (n : ℕ) := one_le_codebookSize (n := n) (by omega : 1 ≤ Fintype.card A) hR0
  have hMN (n : ℕ) := codebookSize_le_pow (n :=
    n) (by omega : 1 ≤ Fintype.card A) (by linarith : rate ≤ 1)
  have hMN' (n : ℕ) : codebookSize (Fintype.card A) n rate ≤ Fintype.card (Fin n → A) := by
    simpa using hMN n
  let eBar : ℕ → ℝ :=
    fun n ↦ (admissiblePaths K n (S n)).sup' (admissiblePaths_nonempty (NeZero.pos K) n (S n))
    (pathEnsembleError (codebookSize (Fintype.card A) n rate)
      (queryBudget (Fintype.card A) n γ) q p (S n))
  choose C hC_mem _ hC_le using fun n ↦ exists_codebook_max_path_error_le (allCodebooks_nonempty
    (hMN' n))
    (fun s _ C _ ↦ pathCodebookError_nonneg _ _ (h_ref n) hq0 hp0 (S n) s C) (eBar :=
      eBar n) fun s hs ↦
      (codebookEnsembleAvg_pathCodebookError_eq (hM1 n) (hMN n) (queryBudget (Fintype.card A) n γ)
        (h_ref n) q p
        (S n) s).trans_le (Finset.le_sup' (f :=
          pathEnsembleError (codebookSize (Fintype.card A) n rate)
        (queryBudget (Fintype.card A) n γ) q p (S n)) hs)
  refine ⟨γ, C, by unfold γ; linarith, hRγ, hC_mem, ?_⟩
  have hpen := tendsto_switchingPenalty_div_atTop ha1 hK hS
  have hlim := (tendsto_card_admissiblePaths_mul_rpow_neg_zero ha1 (NeZero.pos K) hpen
    (swChernoffExp_pos ha1 (half_pos hε))).add ((tendsto_card_admissiblePaths_mul_rpow_neg_zero ha1
    (NeZero.pos K) hpen (show 0 < 1 - rate - γ by linarith)).const_mul 2)
  rw [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun n ↦ ?_) ?_
  · obtain ⟨s, hs⟩ := admissiblePaths_nonempty (NeZero.pos K) n (S n)
    exact (pathCodebookError_nonneg _ _ (h_ref n) hq0 hp0 (S n) s (C n)).trans (Finset.le_sup' (f :=
      fun s' ↦ pathCodebookError (codebookSize (Fintype.card A) n rate) (queryBudget (Fintype.card
      A) n γ) (h_ref n) q p (S n) s' (C n)) hs)
  · filter_upwards [Filter.eventually_ge_atTop 1, hpen.eventually (ge_mem_nhds (half_pos hε))] with
      n hn hpen_n; rw [Finset.sup'_le_iff]; intro s hs
    have heBar_le := sup_pathEnsembleError_le ha hn hq0 hq1 hp0 hp1 hR0 (by linarith) hε hpen_n
    exact (hC_le n s hs).trans ((mul_le_mul_of_nonneg_left heBar_le (Nat.cast_nonneg _)).trans_eq
      (by ring))
/-! ### 5. Dynamic-programming score evaluation (`\label{eq:swDP}` and `\label{eq:swDPscore}`) -/
/-- Dynamic-programming table $F_n(k, \ell)$ summing path-posterior products over length-$n$
state paths ending in state `k` with `ℓ` switches. -/
@[expose] def swDP (p : Fin K → R → A → ℝ) : ∀ {n : ℕ}, (Fin n → R) → (Fin n → A) → Fin K → ℕ → ℝ
  | 0, _, _, _, _ | 1, _, _, _, _ + 1 => 0
  | 1, r, e, k, 0 => p k (r 0) (e 0)
  | n + 2, r, e, k, 0 => p k (r (Fin.last (n + 1))) (e (Fin.last (n + 1))) *
      swDP p (Fin.init r) (Fin.init e) k 0
  | n + 2, r, e, k, ℓ + 1 => p k (r (Fin.last (n + 1))) (e (Fin.last (n + 1))) *
      (swDP p (Fin.init r) (Fin.init e) k (ℓ + 1) +
        ∑ j ∈ Finset.univ.erase k, swDP p (Fin.init r) (Fin.init e) j ℓ)
theorem swDP_eq_sum_pathsEndingWithSwitches (p : Fin K → R → A → ℝ) : ∀ {n : ℕ} (r : Fin (n + 1) →
    R) (e : Fin (n + 1) → A) (k : Fin K) (ℓ : ℕ), swDP p r e k ℓ = ∑ s ∈ pathsEndingWithSwitches K
    (n + 1) ℓ k, pathPosterior p s r e
  | 0, r, e, k, 0 => by simp [swDP, pathsEndSw_one_zero, pathPosterior, constPath]
  | 0, _, _, _, _ + 1 => by simp [swDP, pathsEndSw_one_succ]
  | _ + 1, r, e, k, 0 => by
    rw [swDP, sum_pathsEndSw_ss_zero, swDP_eq_sum_pathsEndingWithSwitches p (Fin.init r)
      (Fin.init e) k 0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s₀ _ ↦ (pathPosterior_snoc p s₀ k r e).symm
  | _ + 1, r, e, k, ℓ + 1 => by
    rw [swDP, sum_pathsEndSw_ss_succ]; simp_rw [swDP_eq_sum_pathsEndingWithSwitches p (Fin.init r)
      (Fin.init e), pathPosterior_snoc, ← Finset.mul_sum, ← mul_add]
theorem switchingMixture_eq_sum_swDP {n : ℕ} (p : Fin K → R → A → ℝ) (S : ℕ) (r : Fin (n + 1) → R)
    (e : Fin (n + 1) → A) : switchingMixture p S r e = (∑ ℓ ∈ Finset.range (S + 1), ∑ k : Fin K,
    swDP p r e k ℓ) / ((admissiblePaths K (n + 1) S).card : ℝ) := by
  rw [switchingMixture, sum_admissiblePaths_succ]; simp_rw [← swDP_eq_sum_pathsEndingWithSwitches]
theorem swDP_succ_eq_sub_total {n : ℕ} (p : Fin K → R → A → ℝ) (r : Fin (n + 2) → R) (e : Fin (n +
    2) → A) (k : Fin K) (ℓ : ℕ) : swDP p r e k (ℓ + 1) = p k (r (Fin.last (n + 1))) (e (Fin.last (n
    + 1))) * (swDP p (Fin.init r) (Fin.init e) k (ℓ + 1) + ((∑ j : Fin K, swDP p (Fin.init r)
    (Fin.init e) j ℓ) - swDP p (Fin.init r) (Fin.init e) k ℓ)) := by
  rw [swDP, Finset.sum_erase_eq_sub (Finset.mem_univ k)]
end Papers.arxiv_2608_22685
end
