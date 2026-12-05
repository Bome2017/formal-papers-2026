module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Kanghui He, Bart De
   Schutter, "On the Value Function of Infinite-Horizon Optimal Control of Piecewise Affine
   Systems", arXiv:2608.19530, https://arxiv.org/abs/2608.19530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19530.SufficientConditions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Entry Bound and Global Piecewise Affinity on Sublevel Sets

Formalizes Section 4.2, Part 2 (`\label{prop:PWA}`, lines 427–440) of `arXiv:2608.19530v1`:
given Assumptions 1–4 (`\label{assum:origin}`–`\label{assum:M}`) and local mode consistency on
$\Omega_r$, proves that every optimal trajectory starting in a sublevel set
$\mathcal{X}_C = \{x \in \mathcal{X}_\infty : J^\star_\infty(x) \le C\}$ enters $\Omega_r$ in at
most $\bar N(r) \le C / \eta_r$ steps ($\eta_r = \lambda(Q) r > 0$), and concludes that the
infinite-horizon optimal value function $J^\star_\infty$ is piecewise affine (`IsPiecewiseAffineOn`)
on every polyhedral subset $S \subseteq \mathcal{X}_C$.

## Main definitions

* `Papers.«arxiv-2608.19530».CitocProblem.firstEntryStep`: first time step $\bar N(x_0, r)$ at
  which the optimal trajectory enters $\Omega_r$ (`root.tex`, line 428).

## Main results

* `Papers.«arxiv-2608.19530».CitocProblem.prop2_part2_uniform_entry_bound`: uniform upper bound
  $\bar N(x_0, r) \le C / (\lambda(Q) r)$ for all $x_0 \in \mathcal{X}_C$ (`root.tex`, lines
  430–439).
* `Papers.«arxiv-2608.19530».CitocProblem.prop2_part2_value_pwa`: Proposition 2, Part 2
  (`\label{prop:PWA}`, lines 427–440), showing that $J^\star_\infty$ is piecewise affine on every
  polyhedral subset $S \subseteq \mathcal{X}_C$.

## Source correspondence

* `root.tex`, Section 4.2 (`\label{prop:PWA}`, lines 427–440):
  - First entry time $\bar N(x_0, r)$ and uniform bound $\bar N(r) \le C / \eta_r$
    (lines 427–439),
  - Global finite-piece PWA structure of $J^\star_\infty$ on polyhedral subsets of
    $\mathcal{X}_C$ (lines 439–440).

## Formalization notes

* In Proposition 2 (`root.tex`, lines 407–424 and 427–440), the proof requires mode consistency
  $f_{\mathrm{PWA}}(x, u) = A_j x + B_j u$ for feasible $(x, u) \in \mathcal{D}$ with
  $x \in \Omega_r$ when showing $J^\star_\infty(x_N) = \|R \bar u\|_p$ at the entry state
  $x_N \in \Omega_r$; formalized via `CitocProblem.ModeConsistentOnBall`.
-/

@[expose] public section

open Set Matrix Filter

namespace Papers.arxiv_2608_19530

/-! ### Local Polyhedral Half-Space Helpers -/

private theorem linear_eq_dotProduct {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (c : ℝ) x, f (c • x) = c * f x)
    (z : Fin d → ℝ) :
    f z = (fun col : Fin d ↦ f (Pi.single col 1)) ⬝ᵥ z := by
  have hz : z = ∑ col : Fin d, z col • Pi.single col (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  have hsum : ∀ (s : Finset (Fin d)) (g : Fin d → (Fin d → ℝ)),
      f (∑ col ∈ s, g col) = ∑ col ∈ s, f (g col) := by
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      have h0 : f 0 = 0 := by
        have := hsmul 0 0
        simpa using this
      simp [h0]
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  conv_lhs => rw [hz]
  rw [hsum]
  simp only [dotProduct, hsmul]
  refine Finset.sum_congr rfl fun col _ ↦ mul_comm _ _

private theorem isMixedPolyhedron_of_dotProduct_le {d : ℕ} {ι : Type*} [Finite ι]
    (a : ι → (Fin d → ℝ)) (b : ι → ℝ) :
    IsMixedPolyhedron {z : Fin d → ℝ | ∀ i, a i ⬝ᵥ z ≤ b i} := by
  let A : Matrix ι (Fin d) ℝ := Matrix.of a
  have heq : {z : Fin d → ℝ | ∀ i, a i ⬝ᵥ z ≤ b i} =
      {z : Fin d → ℝ | (∀ i, (A *ᵥ z) i ≤ b i) ∧
        (∀ j : Fin 0, (0 *ᵥ z) j < (0 : Fin 0 → ℝ) j)} := by
    ext z
    simp [A, mulVec]
  rw [heq]
  exact isMixedPolyhedron_of_finite A b (0 : Matrix (Fin 0) (Fin d) ℝ) 0

private theorem isMixedPolyhedron_of_dotProduct_lt {d : ℕ} {ι : Type*} [Finite ι]
    (a : ι → (Fin d → ℝ)) (b : ι → ℝ) :
    IsMixedPolyhedron {z : Fin d → ℝ | ∀ i, a i ⬝ᵥ z < b i} := by
  let A' : Matrix ι (Fin d) ℝ := Matrix.of a
  have heq : {z : Fin d → ℝ | ∀ i, a i ⬝ᵥ z < b i} =
      {z : Fin d → ℝ | (∀ i : Fin 0, (0 *ᵥ z) i ≤ (0 : Fin 0 → ℝ) i) ∧
        (∀ j, (A' *ᵥ z) j < b j)} := by
    ext z
    simp [A', mulVec]
  rw [heq]
  exact isMixedPolyhedron_of_finite (0 : Matrix (Fin 0) (Fin d) ℝ) 0 A' b

private theorem isMixedPolyhedron_of_linear_le {d : ℕ} {ι : Type*} [Finite ι]
    (f : ι → (Fin d → ℝ) → ℝ) (b : ι → ℝ)
    (hadd : ∀ i x y, f i (x + y) = f i x + f i y)
    (hsmul : ∀ i (c : ℝ) x, f i (c • x) = c * f i x) :
    IsMixedPolyhedron {z : Fin d → ℝ | ∀ i, f i z ≤ b i} := by
  have heq : {z : Fin d → ℝ | ∀ i, f i z ≤ b i} =
      {z : Fin d → ℝ | ∀ i, (fun col ↦ f i (Pi.single col 1)) ⬝ᵥ z ≤ b i} := by
    ext z
    exact forall_congr' fun i ↦ by rw [linear_eq_dotProduct (f i) (hadd i) (hsmul i) z]
  rw [heq]
  exact isMixedPolyhedron_of_dotProduct_le _ b

/-! ### Uniform Entry Bound and Proposition 2 Part 2 (`\label{prop:PWA}`, lines 427–440) -/

/-- First time step $\bar N(x_0, r) \ge 0$ at which the optimal trajectory from $x_0$ enters
$\Omega_r$, with $\bar N(x_0, r) = 0$ when $x_0 \in \Omega_r$ (`root.tex`, line 428). -/
noncomputable def CitocProblem.firstEntryStep {n m nQ mR : ℕ}
    (hn : 0 < n) (hnQ : 0 < nQ) (prob : CitocProblem n m nQ mR) (wp : prob.WellPosed)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ wp.feasibleSet) {r : ℝ} (hr : 0 < r) : ℕ := by
  classical
  have hex : ∃ N : ℕ, prob.sys.traj x₀ (wp.optInput x₀) N ∈ normBall prob.normType r := by
    obtain ⟨N, _, hN⟩ := prob.lemma2_finite_entry hn hnQ wp hx₀ hr
    exact ⟨N, hN⟩
  exact Nat.find hex

private theorem firstEntryStep_mem {n m nQ mR : ℕ}
    (hn : 0 < n) (hnQ : 0 < nQ) (prob : CitocProblem n m nQ mR) (wp : prob.WellPosed)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ wp.feasibleSet) {r : ℝ} (hr : 0 < r) :
    prob.sys.traj x₀ (wp.optInput x₀) (prob.firstEntryStep hn hnQ wp hx₀ hr) ∈
      normBall prob.normType r := by
  classical
  have hex : ∃ N : ℕ, prob.sys.traj x₀ (wp.optInput x₀) N ∈ normBall prob.normType r := by
    obtain ⟨N, _, hN⟩ := prob.lemma2_finite_entry hn hnQ wp hx₀ hr
    exact ⟨N, hN⟩
  exact Nat.find_spec hex

private theorem not_mem_of_lt_firstEntryStep {n m nQ mR : ℕ}
    (hn : 0 < n) (hnQ : 0 < nQ) (prob : CitocProblem n m nQ mR) (wp : prob.WellPosed)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ wp.feasibleSet) {r : ℝ} (hr : 0 < r)
    {t : ℕ} (ht : t < prob.firstEntryStep hn hnQ wp hx₀ hr) :
    prob.sys.traj x₀ (wp.optInput x₀) t ∉ normBall prob.normType r := by
  classical
  have hex : ∃ N : ℕ, prob.sys.traj x₀ (wp.optInput x₀) N ∈ normBall prob.normType r := by
    obtain ⟨N, _, hN⟩ := prob.lemma2_finite_entry hn hnQ wp hx₀ hr
    exact ⟨N, hN⟩
  exact Nat.find_min hex ht

/-- Uniform entry bound (`root.tex`, lines 430–439): on any sublevel set $\mathcal{X}_C$
($C \ge 0$), the first entry step $\bar N(x_0, r)$ into $\Omega_r$ satisfies
$\bar N(x_0, r) \le C / \eta_r$ where $\eta_r = \lambda(Q) r > 0$. -/
theorem CitocProblem.prop2_part2_uniform_entry_bound {n m nQ mR : ℕ}
    (hn : 0 < n) (hnQ : 0 < nQ) (prob : CitocProblem n m nQ mR) (wp : prob.WellPosed)
    {C : ℝ} {r : ℝ} (hr : 0 < r)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ prob.sublevelSet wp C) :
    ((prob.firstEntryStep hn hnQ wp hx₀.1 hr : ℕ) : ℝ) ≤
      C / (coercivityLambda prob.normType prob.Q * r) := by
  let N := prob.firstEntryStep hn hnQ wp hx₀.1 hr
  let eta := coercivityLambda prob.normType prob.Q * r
  have heta_pos : 0 < eta :=
    mul_pos (coercivityLambda_pos hn hnQ prob.normType wp.q_injective) hr
  have hsum_le : (N : ℝ) * eta ≤ C := by
    calc
      (N : ℝ) * eta
          = ∑ _t ∈ Finset.range N, eta := by simp [nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range N,
            stageCost prob.normType prob.Q prob.R
              (prob.sys.traj x₀ (wp.optInput x₀) t) (wp.optInput x₀ t) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hnot := not_mem_of_lt_firstEntryStep hn hnQ prob wp hx₀.1 hr
              (Finset.mem_range.mp ht)
            have hgt : r < stageNorm prob.normType (prob.sys.traj x₀ (wp.optInput x₀) t) :=
              lt_of_not_ge hnot
            have hq := stageNorm_mulVec_ge_lambda hn hnQ prob.normType prob.Q
              (prob.sys.traj x₀ (wp.optInput x₀) t)
            calc
              eta ≤ coercivityLambda prob.normType prob.Q *
                    stageNorm prob.normType (prob.sys.traj x₀ (wp.optInput x₀) t) :=
                  mul_le_mul_of_nonneg_left hgt.le
                    (coercivityLambda_pos hn hnQ prob.normType wp.q_injective).le
              _ ≤ stageNorm prob.normType (prob.Q *ᵥ prob.sys.traj x₀ (wp.optInput x₀) t) := hq
              _ ≤ stageCost prob.normType prob.Q prob.R
                    (prob.sys.traj x₀ (wp.optInput x₀) t) (wp.optInput x₀ t) :=
                  le_add_of_nonneg_right (stageNorm_nonneg _ _)
      _ ≤ ∑' t : ℕ, stageCost prob.normType prob.Q prob.R
            (prob.sys.traj x₀ (wp.optInput x₀) t) (wp.optInput x₀ t) :=
          (wp.opt_summable x₀ hx₀.1).sum_le_tsum (Finset.range N)
            fun t _ ↦ stageCost_nonneg _ _ _ _ _
      _ = wp.optValue x₀ := (wp.opt_value_eq x₀ hx₀.1).symm
      _ ≤ C := hx₀.2
  exact (le_div_iff₀ heta_pos).mpr hsum_le

/-- If `V x ≤ t ↔ ∃ k, Fin.snoc x t ∈ Epi k` holds on a polyhedral set `S` for a finite family
of mixed-polyhedral epigraphs `Epi k`, then `x ↦ ![V x]` is piecewise affine on `S`. -/
private theorem isPiecewiseAffineOn_of_mixedPolyhedra_epi {n K : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsPolyhedralSet S)
    {Epi : Fin K → Set (Fin (n + 1) → ℝ)} (hEpi : ∀ k, IsMixedPolyhedron (Epi k))
    {V : (Fin n → ℝ) → ℝ}
    (hV : ∀ x ∈ S, ∀ t : ℝ, V x ≤ t ↔ ∃ k : Fin K, Fin.snoc x t ∈ Epi k) :
    IsPiecewiseAffineOn (fun x ↦ ![V x]) S := by
  obtain ⟨NS, PS, hpartS⟩ := hS
  have hrep : ∀ k : Fin K, ∃ (m₁ m₂ : ℕ) (D₁ : Matrix (Fin m₁) (Fin (n + 1)) ℝ)
      (d₁ : Fin m₁ → ℝ) (D₂ : Matrix (Fin m₂) (Fin (n + 1)) ℝ) (d₂ : Fin m₂ → ℝ),
      Epi k = {z | (∀ i, (D₁ *ᵥ z) i ≤ d₁ i) ∧ (∀ j, (D₂ *ᵥ z) j < d₂ j)} :=
    fun k ↦ isMixedPolyhedron_iff.mp (hEpi k)
  choose m₁ m₂ D₁ d₁ D₂ d₂ hEpi_eq using hrep
  let Cand := Σ k : Fin K, Fin (m₁ k)
  let slope (c : Cand) (a : Fin n) : ℝ :=
    if D₁ c.1 c.2 (Fin.last n) < 0 then D₁ c.1 c.2 a.castSucc / (-D₁ c.1 c.2 (Fin.last n)) else 0
  let off (c : Cand) : ℝ :=
    if D₁ c.1 c.2 (Fin.last n) < 0 then -d₁ c.1 c.2 / (-D₁ c.1 c.2 (Fin.last n)) else 0
  let g (c : Cand) (x : Fin n → ℝ) : ℝ := slope c ⬝ᵥ x + off c
  have hg_eq : ∀ (c : Cand), D₁ c.1 c.2 (Fin.last n) < 0 → ∀ x : Fin n → ℝ,
      g c x = ((∑ a : Fin n, D₁ c.1 c.2 a.castSucc * x a) - d₁ c.1 c.2) /
        (-D₁ c.1 c.2 (Fin.last n)) := by
    intro c hneg x
    simp only [g, slope, off, hneg, ↓reduceIte, dotProduct]
    rw [sub_div, Finset.sum_div, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ div_mul_eq_mul_div _ _ _
    · exact neg_div _ _
  have hD₁_snoc : ∀ (k : Fin K) (i : Fin (m₁ k)) (x : Fin n → ℝ) (t : ℝ),
      (D₁ k *ᵥ Fin.snoc x t) i =
        (∑ a : Fin n, D₁ k i a.castSucc * x a) + D₁ k i (Fin.last n) * t := by
    intro k i x t; simp only [mulVec, dotProduct]; rw [Fin.sum_univ_castSucc]; simp
  have hD₂_snoc : ∀ (k : Fin K) (j : Fin (m₂ k)) (x : Fin n → ℝ) (t : ℝ),
      (D₂ k *ᵥ Fin.snoc x t) j =
        (∑ a : Fin n, D₂ k j a.castSucc * x a) + D₂ k j (Fin.last n) * t := by
    intro k j x t; simp only [mulVec, dotProduct]; rw [Fin.sum_univ_castSucc]; simp
  have hex_cand : ∀ x ∈ S, ∃ c : Cand,
      D₁ c.1 c.2 (Fin.last n) < 0 ∧ Fin.snoc x (g c x) ∈ Epi c.1 ∧ V x = g c x := by
    intro x hx
    obtain ⟨k, hk⟩ := (hV x hx (V x)).mp le_rfl
    have hk' : (∀ i, (D₁ k *ᵥ Fin.snoc x (V x)) i ≤ d₁ k i) ∧
        (∀ j, (D₂ k *ᵥ Fin.snoc x (V x)) j < d₂ k j) := by
      simpa [hEpi_eq k] using hk
    by_contra hno
    push Not at hno
    have hlt_all : ∀ i : Fin (m₁ k), D₁ k i (Fin.last n) < 0 → g ⟨k, i⟩ x < V x := by
      intro i hneg
      have hle : g ⟨k, i⟩ x ≤ V x := by
        rw [hg_eq ⟨k, i⟩ hneg, div_le_iff₀ (neg_pos.mpr hneg)]
        have hi := hk'.1 i; rw [hD₁_snoc] at hi; linarith
      refine lt_of_le_of_ne hle fun heq ↦ hno ⟨k, i⟩ hneg ?_ heq.symm
      rw [heq]; exact hk
    let neg1 : Finset (Fin (m₁ k)) := Finset.univ.filter fun i ↦ D₁ k i (Fin.last n) < 0
    let neg2 : Finset (Fin (m₂ k)) := Finset.univ.filter fun j ↦ D₂ k j (Fin.last n) < 0
    let lb2 (j : Fin (m₂ k)) : ℝ :=
      ((∑ a : Fin n, D₂ k j a.castSucc * x a) - d₂ k j) / (-D₂ k j (Fin.last n))
    let b1 : ℝ := if h1 : neg1.Nonempty then
        Finset.sup' neg1 h1 (fun i ↦ g ⟨k, i⟩ x) else V x - 1
    let b2 : ℝ := if h2 : neg2.Nonempty then
        Finset.sup' neg2 h2 lb2 else V x - 1
    have hb1_lt : b1 < V x := by
      dsimp [b1]; split_ifs with h1
      · rw [Finset.sup'_lt_iff]; intro i hi; exact hlt_all i (Finset.mem_filter.mp hi).2
      · linarith
    have hb2_lt : b2 < V x := by
      dsimp [b2]; split_ifs with h2
      · rw [Finset.sup'_lt_iff]; intro j hj
        have hneg := (Finset.mem_filter.mp hj).2
        rw [div_lt_iff₀ (neg_pos.mpr hneg)]
        have hj0 := hk'.2 j; rw [hD₂_snoc] at hj0; linarith
      · linarith
    let t := (max b1 b2 + V x) / 2
    have ht_lt : t < V x := by have := max_lt hb1_lt hb2_lt; dsimp [t]; linarith
    have ht_epi : Fin.snoc x t ∈ Epi k := by
      rw [hEpi_eq k]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [hD₁_snoc]
        by_cases hneg : D₁ k i (Fin.last n) < 0
        · have hi_mem : i ∈ neg1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩
          have hgi_le : g ⟨k, i⟩ x ≤ t := by
            have hle1 : g ⟨k, i⟩ x ≤ b1 := by
              have hne1 : neg1.Nonempty := ⟨i, hi_mem⟩
              dsimp [b1]; simp only [hne1, ↓reduceDIte]
              exact Finset.le_sup' (fun r ↦ g ⟨k, r⟩ x) hi_mem
            dsimp [t]; linarith [le_max_left b1 b2]
          rw [hg_eq ⟨k, i⟩ hneg, div_le_iff₀ (neg_pos.mpr hneg)] at hgi_le; linarith
        · push Not at hneg; have hi0 := hk'.1 i; rw [hD₁_snoc] at hi0; nlinarith
      · rw [hD₂_snoc]
        by_cases hneg : D₂ k j (Fin.last n) < 0
        · have hj_mem : j ∈ neg2 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩
          have hgj_lt : lb2 j < t := by
            have hle2 : lb2 j ≤ b2 := by
              have hne2 : neg2.Nonempty := ⟨j, hj_mem⟩
              dsimp [b2]; simp only [hne2, ↓reduceDIte]
              exact Finset.le_sup' lb2 hj_mem
            dsimp [t]; linarith [le_max_right b1 b2]
          rw [div_lt_iff₀ (neg_pos.mpr hneg)] at hgj_lt; linarith
        · push Not at hneg; have hj0 := hk'.2 j; rw [hD₂_snoc] at hj0; nlinarith
    have hV_le_t : V x ≤ t := (hV x hx t).mpr ⟨k, ht_epi⟩
    linarith
  let ι := (Σ (c : Cand), Fin (m₁ c.1) ⊕ Fin (m₂ c.1)) ⊕ (Cand × Cand)
  let H : ι → Set (Fin n → ℝ) := fun u ↦
    match u with
    | Sum.inl ⟨c, Sum.inl r⟩ => {x | (D₁ c.1 *ᵥ Fin.snoc x (g c x)) r ≤ d₁ c.1 r}
    | Sum.inl ⟨c, Sum.inr s⟩ => {x | (D₂ c.1 *ᵥ Fin.snoc x (g c x)) s < d₂ c.1 s}
    | Sum.inr (c₁, c₂) => {x | g c₁ x ≤ g c₂ x}
  have hH_poly : ∀ u : ι, IsMixedPolyhedron (H u) ∧ IsMixedPolyhedron (H u)ᶜ := by
    have hle_poly : ∀ (a : Fin n → ℝ) (b : ℝ),
        IsMixedPolyhedron {x : Fin n → ℝ | a ⬝ᵥ x ≤ b} ∧
        IsMixedPolyhedron ({x : Fin n → ℝ | a ⬝ᵥ x ≤ b})ᶜ := by
      intro a b
      have heq0 : {x : Fin n → ℝ | a ⬝ᵥ x ≤ b} =
          {x : Fin n → ℝ | ∀ _ : Unit, a ⬝ᵥ x ≤ b} := by ext x; simp
      refine ⟨by rw [heq0]; exact isMixedPolyhedron_of_dotProduct_le _ _, ?_⟩
      have heq : ({x : Fin n → ℝ | a ⬝ᵥ x ≤ b})ᶜ =
          {x : Fin n → ℝ | ∀ _ : Unit, (-a) ⬝ᵥ x < -b} := by
        ext x; simp only [mem_compl_iff, mem_ofPred_eq, not_le, neg_dotProduct]
        exact ⟨fun h _ ↦ neg_lt_neg h, fun h ↦ lt_of_neg_lt_neg (h ())⟩
      rw [heq]; exact isMixedPolyhedron_of_dotProduct_lt _ _
    have hlt_poly : ∀ (a : Fin n → ℝ) (b : ℝ),
        IsMixedPolyhedron {x : Fin n → ℝ | a ⬝ᵥ x < b} ∧
        IsMixedPolyhedron ({x : Fin n → ℝ | a ⬝ᵥ x < b})ᶜ := by
      intro a b
      have heq0 : {x : Fin n → ℝ | a ⬝ᵥ x < b} =
          {x : Fin n → ℝ | ∀ _ : Unit, a ⬝ᵥ x < b} := by ext x; simp
      refine ⟨by rw [heq0]; exact isMixedPolyhedron_of_dotProduct_lt _ _, ?_⟩
      have heq : ({x : Fin n → ℝ | a ⬝ᵥ x < b})ᶜ =
          {x : Fin n → ℝ | ∀ _ : Unit, (-a) ⬝ᵥ x ≤ -b} := by
        ext x; simp only [mem_compl_iff, mem_ofPred_eq, not_lt, neg_dotProduct]
        exact ⟨fun h _ ↦ neg_le_neg h, fun h ↦ le_of_neg_le_neg (h ())⟩
      rw [heq]; exact isMixedPolyhedron_of_dotProduct_le _ _
    intro u
    rcases u with ⟨c, r | s⟩ | ⟨c₁, c₂⟩
    · have heq : H (Sum.inl ⟨c, Sum.inl r⟩) =
          {x : Fin n → ℝ |
            (fun col : Fin n ↦
              D₁ c.1 r col.castSucc + D₁ c.1 r (Fin.last n) * slope c col) ⬝ᵥ x ≤
            d₁ c.1 r - D₁ c.1 r (Fin.last n) * off c} := by
        ext x
        simp only [H, mem_ofPred_eq, hD₁_snoc, g, dotProduct, add_mul, Finset.sum_add_distrib,
          mul_add, Finset.mul_sum, mul_assoc]
        constructor <;> intro h <;> linarith
      rw [heq]; exact hle_poly _ _
    · have heq : H (Sum.inl ⟨c, Sum.inr s⟩) =
          {x : Fin n → ℝ |
            (fun col : Fin n ↦
              D₂ c.1 s col.castSucc + D₂ c.1 s (Fin.last n) * slope c col) ⬝ᵥ x <
            d₂ c.1 s - D₂ c.1 s (Fin.last n) * off c} := by
        ext x
        simp only [H, mem_ofPred_eq, hD₂_snoc, g, dotProduct, add_mul, Finset.sum_add_distrib,
          mul_add, Finset.mul_sum, mul_assoc]
        constructor <;> intro h <;> linarith
      rw [heq]; exact hlt_poly _ _
    · have heq : H (Sum.inr (c₁, c₂)) =
          {x : Fin n → ℝ | (fun col : Fin n ↦ slope c₁ col - slope c₂ col) ⬝ᵥ x ≤
            off c₂ - off c₁} := by
        ext x
        simp only [H, mem_ofPred_eq, g, dotProduct, sub_mul, Finset.sum_sub_distrib]
        constructor <;> intro h <;> linarith
      rw [heq]; exact hle_poly _ _
  have hInter_fin : ∀ {d : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
      (S : κ → Set (Fin d → ℝ)),
      (∀ i, IsMixedPolyhedron (S i)) → IsMixedPolyhedron (⋂ i, S i) := by
    intro d κ _ _ S hS_i
    have haux : ∀ s : Finset κ, IsMixedPolyhedron (⋂ i ∈ s, S i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isMixedPolyhedron_univ d
      | @insert a s' _ ih =>
        rw [Finset.set_biInter_insert]
        exact isMixedPolyhedron_inter (hS_i a) ih
    have huniv : (⋂ i, S i) = ⋂ i ∈ (Finset.univ : Finset κ), S i := by ext x; simp
    rw [huniv]; exact haux Finset.univ
  let Atom (τ : ι → Bool) : Set (Fin n → ℝ) := ⋂ u : ι, if τ u then H u else (H u)ᶜ
  have hAtom_poly : ∀ τ : ι → Bool, IsMixedPolyhedron (Atom τ) := by
    intro τ
    dsimp only [Atom]
    exact hInter_fin (fun u : ι ↦ if τ u then H u else (H u)ᶜ) fun u ↦ by
      cases hτ : τ u
      · simpa using (hH_poly u).2
      · simpa using (hH_poly u).1
  let idx := {p : Fin NS × (ι → Bool) // (PS p.1 ∩ Atom p.2).Nonempty}
  have hfin : Finite idx := Subtype.finite
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin idx
  have hMpos : 0 < M := by
    obtain ⟨x₀, hx₀⟩ := hpartS.2.2.1 ⟨0, hpartS.1⟩
    let τ₀ : ι → Bool := fun u ↦ @decide (x₀ ∈ H u) (Classical.propDecidable _)
    have hx₀A : x₀ ∈ Atom τ₀ := by
      refine mem_iInter.mpr fun u ↦ ?_; by_cases hx₀u : x₀ ∈ H u <;> simp [τ₀, hx₀u]
    exact Fin.pos (e ⟨(⟨0, hpartS.1⟩, τ₀), ⟨x₀, hx₀, hx₀A⟩⟩)
  have hcand_cell : ∀ (p : Fin NS) (τ : ι → Bool), (PS p ∩ Atom τ).Nonempty →
      ∃ c₀ : Cand, ∀ x ∈ PS p ∩ Atom τ, V x = g c₀ x := by
    intro p τ ⟨x₀, hx₀P, hx₀A⟩
    have hx₀S : x₀ ∈ S := by rw [hpartS.2.2.2.2]; exact mem_iUnion.mpr ⟨p, hx₀P⟩
    obtain ⟨c₀, _, hc₀_epi, hc₀_eq⟩ := hex_cand x₀ hx₀S
    refine ⟨c₀, fun x ⟨hxP, hxA⟩ ↦ ?_⟩
    have hxS : x ∈ S := by rw [hpartS.2.2.2.2]; exact mem_iUnion.mpr ⟨p, hxP⟩
    have hepi_transfer : ∀ (c : Cand) (y z : Fin n → ℝ),
        y ∈ Atom τ → z ∈ Atom τ → Fin.snoc y (g c y) ∈ Epi c.1 →
        Fin.snoc z (g c z) ∈ Epi c.1 := by
      intro c y z hy hz hepi_y
      rw [hEpi_eq c.1] at hepi_y ⊢
      refine ⟨fun r ↦ ?_, fun s ↦ ?_⟩
      · have hyu := mem_iInter.mp hy (Sum.inl ⟨c, Sum.inl r⟩)
        have hzu := mem_iInter.mp hz (Sum.inl ⟨c, Sum.inl r⟩)
        cases hτ : τ (Sum.inl ⟨c, Sum.inl r⟩)
        · simp only [hτ, Bool.false_eq_true, ↓reduceIte, mem_compl_iff] at hyu
          exact absurd (hepi_y.1 r) hyu
        · simp only [hτ, ↓reduceIte] at hzu; exact hzu
      · have hyu := mem_iInter.mp hy (Sum.inl ⟨c, Sum.inr s⟩)
        have hzu := mem_iInter.mp hz (Sum.inl ⟨c, Sum.inr s⟩)
        cases hτ : τ (Sum.inl ⟨c, Sum.inr s⟩)
        · simp only [hτ, Bool.false_eq_true, ↓reduceIte, mem_compl_iff] at hyu
          exact absurd (hepi_y.2 s) hyu
        · simp only [hτ, ↓reduceIte] at hzu; exact hzu
    have hV_le_c₀ : V x ≤ g c₀ x :=
      (hV x hxS (g c₀ x)).mpr ⟨c₀.1, hepi_transfer c₀ x₀ x hx₀A hxA hc₀_epi⟩
    obtain ⟨c₁, _, hc₁_epi, hc₁_eq⟩ := hex_cand x hxS
    have hV₀_le_c₁ : V x₀ ≤ g c₁ x₀ :=
      (hV x₀ hx₀S (g c₁ x₀)).mpr ⟨c₁.1, hepi_transfer c₁ x x₀ hxA hx₀A hc₁_epi⟩
    have hle_at_x₀ : g c₀ x₀ ≤ g c₁ x₀ := by linarith
    have hc₀_le_c₁ : g c₀ x ≤ g c₁ x := by
      have hyu := mem_iInter.mp hx₀A (Sum.inr (c₀, c₁))
      have hzu := mem_iInter.mp hxA (Sum.inr (c₀, c₁))
      cases hτ : τ (Sum.inr (c₀, c₁))
      · simp only [hτ, Bool.false_eq_true, ↓reduceIte, mem_compl_iff] at hyu
        exact absurd hle_at_x₀ hyu
      · simp only [hτ, ↓reduceIte] at hzu; exact hzu
    linarith
  choose cOf hcOf using fun m : Fin M ↦ hcand_cell (e.symm m).1.1 (e.symm m).1.2 (e.symm m).2
  refine isPiecewiseAffineOn_iff.mpr ⟨M,
    fun m ↦ PS (e.symm m).1.1 ∩ Atom (e.symm m).1.2,
    fun m ↦ Matrix.of fun (_ : Fin 1) a ↦ slope (cOf m) a,
    fun m ↦ ![off (cOf m)], ?_, ?_⟩
  · refine isPolyhedralPartition_iff.mpr ⟨hMpos,
      fun m ↦ isMixedPolyhedron_inter (hpartS.2.1 _) (hAtom_poly _),
      fun m ↦ (e.symm m).2, fun m₁ m₂ hm ↦ ?_, ?_⟩
    · rw [disjoint_left]
      intro x hx₁ hx₂
      have hne : e.symm m₁ ≠ e.symm m₂ := fun h ↦ hm (e.symm.injective h)
      have hp : (e.symm m₁).1 ≠ (e.symm m₂).1 := fun h ↦ hne (Subtype.ext h)
      by_cases h1 : (e.symm m₁).1.1 = (e.symm m₂).1.1
      · have h2 : (e.symm m₁).1.2 ≠ (e.symm m₂).1.2 := fun h ↦ hp (Prod.ext h1 h)
        obtain ⟨u, hu⟩ := Function.ne_iff.mp h2
        have hx1u := mem_iInter.mp hx₁.2 u
        have hx2u := mem_iInter.mp hx₂.2 u
        cases hτ1 : (e.symm m₁).1.2 u <;> cases hτ2 : (e.symm m₂).1.2 u
        · exact hu (hτ1.trans hτ2.symm)
        · simp only [hτ1, Bool.false_eq_true, ↓reduceIte, mem_compl_iff] at hx1u
          simp only [hτ2, ↓reduceIte] at hx2u; exact hx1u hx2u
        · simp only [hτ1, ↓reduceIte] at hx1u
          simp only [hτ2, Bool.false_eq_true, ↓reduceIte, mem_compl_iff] at hx2u; exact hx2u hx1u
        · exact hu (hτ1.trans hτ2.symm)
      · exact disjoint_left.mp (hpartS.2.2.2.1 _ _ h1) hx₁.1 hx₂.1
    · ext x
      simp only [mem_iUnion, mem_inter_iff]
      constructor
      · intro hxS
        have hxP : x ∈ ⋃ p, PS p := by rwa [← hpartS.2.2.2.2]
        obtain ⟨p, hp⟩ := mem_iUnion.mp hxP
        let τ : ι → Bool := fun u ↦ @decide (x ∈ H u) (Classical.propDecidable _)
        have hxA : x ∈ Atom τ := by
          refine mem_iInter.mpr fun u ↦ ?_; by_cases hxu : x ∈ H u <;> simp [τ, hxu]
        refine ⟨e ⟨(p, τ), ⟨x, hp, hxA⟩⟩, ?_⟩
        simpa using And.intro hp hxA
      · rintro ⟨m, hxP, _⟩
        rw [hpartS.2.2.2.2]; exact mem_iUnion.mpr ⟨(e.symm m).1.1, hxP⟩
  · intro m x hxm
    ext r; fin_cases r
    have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [h0]
    simp only [Matrix.cons_val_fin_one, hcOf m x hxm, g, mulVec, dotProduct, Matrix.of_apply,
      Pi.add_apply]

/-- Affine state rollout along a fixed finite mode sequence
`σ : Fin H → Fin prob.sys.numRegions`. -/
private def modeSeqState {n m nQ mR H : ℕ} (prob : CitocProblem n m nQ mR)
    (σ : Fin H → Fin prob.sys.numRegions) :
    ℕ → (Fin n → ℝ) → (Fin H → (Fin m → ℝ)) → (Fin n → ℝ)
  | 0 => fun x₀ _ ↦ x₀
  | t + 1 => fun x₀ u ↦
      if h : t < H then
        prob.sys.stateMat (σ ⟨t, h⟩) *ᵥ modeSeqState prob σ t x₀ u +
          prob.sys.inputMat (σ ⟨t, h⟩) *ᵥ u ⟨t, h⟩ + prob.sys.offset (σ ⟨t, h⟩)
      else 0

private theorem modeSeqState_affine {n m nQ mR H : ℕ} (prob : CitocProblem n m nQ mR)
    (σ : Fin H → Fin prob.sys.numRegions) (t : ℕ) :
    ∃ (Mx : Matrix (Fin n) (Fin n) ℝ) (Mu : Matrix (Fin n) (Fin (H * m)) ℝ) (c : Fin n → ℝ),
      ∀ (x₀ : Fin n → ℝ) (uFlat : Fin (H * m) → ℝ),
        modeSeqState prob σ t x₀ (fun s b ↦ uFlat (finProdFinEquiv (s, b))) =
          Mx *ᵥ x₀ + Mu *ᵥ uFlat + c := by
  induction t with
  | zero =>
    refine ⟨1, 0, 0, fun x₀ uFlat ↦ ?_⟩; simp [modeSeqState, one_mulVec]
  | succ t ih =>
    by_cases h : t < H
    · obtain ⟨Mx, Mu, c, hih⟩ := ih
      let A := prob.sys.stateMat (σ ⟨t, h⟩)
      let B := prob.sys.inputMat (σ ⟨t, h⟩)
      let f := prob.sys.offset (σ ⟨t, h⟩)
      let Sel : Matrix (Fin m) (Fin (H * m)) ℝ :=
        Matrix.of fun b col ↦ if col = finProdFinEquiv (⟨t, h⟩, b) then 1 else 0
      have hSel : ∀ uFlat : Fin (H * m) → ℝ,
          Sel *ᵥ uFlat = fun b ↦ uFlat (finProdFinEquiv (⟨t, h⟩, b)) := by
        intro uFlat; ext b; simp [Sel, mulVec, dotProduct]
      refine ⟨A * Mx, A * Mu + B * Sel, A *ᵥ c + f, fun x₀ uFlat ↦ ?_⟩
      dsimp [modeSeqState]
      simp only [h, ↓reduceDIte]
      rw [hih, ← hSel uFlat]
      simp only [mulVec_add, add_mulVec, ← mulVec_mulVec, A, B, f]
      abel
    · refine ⟨0, 0, 0, fun x₀ uFlat ↦ ?_⟩
      dsimp [modeSeqState]; simp only [h, ↓reduceDIte, zero_mulVec, add_zero]

private theorem modeSeqState_eq_traj {n m nQ mR H : ℕ} (prob : CitocProblem n m nQ mR)
    (σ : Fin H → Fin prob.sys.numRegions) (x₀ : Fin n → ℝ) (u : Fin H → (Fin m → ℝ))
    (hreg : ∀ t : Fin H, stackStateInput (modeSeqState prob σ t.1 x₀ u) (u t) ∈
      prob.sys.jointRegions (σ t))
    {t : ℕ} (ht : t ≤ H) :
    modeSeqState prob σ t x₀ u =
      prob.sys.traj x₀ (fun k ↦ if hk : k < H then u ⟨k, hk⟩ else 0) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < H := Nat.lt_of_succ_le ht
    dsimp [modeSeqState]
    simp only [hlt, ↓reduceDIte, PwaSystem.traj_succ]
    rw [← ih (Nat.le_of_lt hlt)]
    exact (prob.sys.eval_eq_of_mem (hreg ⟨t, hlt⟩)).symm

private theorem isMixedPolyhedron_iInter_finset {d : ℕ} {ι : Type*} [Finite ι]
    (S : ι → Set (Fin d → ℝ)) (hS : ∀ i, IsMixedPolyhedron (S i)) :
    IsMixedPolyhedron (⋂ i, S i) := by
  classical
  have := Fintype.ofFinite ι
  have haux : ∀ s : Finset ι, IsMixedPolyhedron (⋂ i ∈ s, S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isMixedPolyhedron_univ d
    | @insert a s' _ ih =>
      rw [Finset.set_biInter_insert]
      exact isMixedPolyhedron_inter (hS a) ih
  have huniv : (⋂ i, S i) = ⋂ i ∈ (Finset.univ : Finset ι), S i := by ext x; simp
  rw [huniv]; exact haux Finset.univ

private theorem modeSeqEpigraph_isMixedPolyhedron {n m nQ mR H : ℕ}
    (prob : CitocProblem n m nQ mR) (σ : Fin H → Fin prob.sys.numRegions) :
    IsMixedPolyhedron
      {xt : Fin (n + 1) → ℝ | ∃ u : Fin H → (Fin m → ℝ),
        (∀ t : Fin H, stackStateInput (modeSeqState prob σ t.1 (Fin.init xt) u) (u t) ∈
          prob.sys.jointRegions (σ t)) ∧
        modeSeqState prob σ H (Fin.init xt) u = 0 ∧
        (∑ t : Fin H, stageCost prob.normType prob.Q prob.R
          (modeSeqState prob σ t.1 (Fin.init xt) u) (u t)) ≤ xt (Fin.last n)} := by
  let sDimX := stageNormSlackDim prob.normType nQ
  let sDimU := stageNormSlackDim prob.normType mR
  obtain ⟨kX, HyX, HzX, cX, hgeX, hattX⟩ := exists_stageNorm_lp_gadget prob.normType nQ
  obtain ⟨kU, HyU, HzU, cU, hgeU, hattU⟩ := exists_stageNorm_lp_gadget prob.normType mR
  let W := H * m + (H * sDimX + H * sDimU)
  let getU (w : Fin W → ℝ) (t : Fin H) (b : Fin m) : ℝ :=
    w (Fin.castAdd (H * sDimX + H * sDimU) (finProdFinEquiv (t, b)))
  let getZX (w : Fin W → ℝ) (t : Fin H) (b : Fin sDimX) : ℝ :=
    w (Fin.natAdd (H * m) (Fin.castAdd (H * sDimU) (finProdFinEquiv (t, b))))
  let getZU (w : Fin W → ℝ) (t : Fin H) (b : Fin sDimU) : ℝ :=
    w (Fin.natAdd (H * m) (Fin.natAdd (H * sDimX) (finProdFinEquiv (t, b))))
  let xPart (z : Fin ((n + 1) + W) → ℝ) : Fin n → ℝ := fun a ↦ z (Fin.castAdd W a.castSucc)
  let tPart (z : Fin ((n + 1) + W) → ℝ) : ℝ := z (Fin.castAdd W (Fin.last n))
  let wPart (z : Fin ((n + 1) + W) → ℝ) : Fin W → ℝ := fun b ↦ z (Fin.natAdd (n + 1) b)
  let P_all : Set (Fin ((n + 1) + W) → ℝ) :=
    {z |
      (∀ t : Fin H, stackStateInput (modeSeqState prob σ t.1 (xPart z) (getU (wPart z)))
        (getU (wPart z) t) ∈ prob.sys.jointRegions (σ t)) ∧
      modeSeqState prob σ H (xPart z) (getU (wPart z)) = 0 ∧
      (∀ t : Fin H, ∀ i : Fin kX,
        (HyX *ᵥ (prob.Q *ᵥ modeSeqState prob σ t.1 (xPart z) (getU (wPart z))) +
          HzX *ᵥ getZX (wPart z) t) i ≤ 0) ∧
      (∀ t : Fin H, ∀ i : Fin kU,
        (HyU *ᵥ (prob.R *ᵥ getU (wPart z) t) + HzU *ᵥ getZU (wPart z) t) i ≤ 0) ∧
      (∑ t : Fin H, (cX ⬝ᵥ getZX (wPart z) t + cU ⬝ᵥ getZU (wPart z) t)) ≤ tPart z}
  have hstate_aff : ∀ s : ℕ, ∃ (E : Matrix (Fin n) (Fin ((n + 1) + W)) ℝ) (d : Fin n → ℝ),
      ∀ z : Fin ((n + 1) + W) → ℝ,
        modeSeqState prob σ s (xPart z) (getU (wPart z)) = E *ᵥ z + d := by
    intro s
    obtain ⟨Mx, Mu, c, hst⟩ := modeSeqState_affine prob σ s
    let lin (r : Fin n) (z : Fin ((n + 1) + W) → ℝ) : ℝ :=
      (Mx *ᵥ xPart z + Mu *ᵥ fun uIdx ↦ wPart z (Fin.castAdd _ uIdx)) r
    refine ⟨Matrix.of fun r col ↦ lin r (Pi.single col 1), c, fun z ↦ ?_⟩
    rw [hst (xPart z) (fun uIdx ↦ wPart z (Fin.castAdd _ uIdx))]
    ext r
    simp only [Pi.add_apply, mulVec, dotProduct, Matrix.of_apply]
    have hlin := linear_eq_dotProduct (lin r)
      (fun z₁ z₂ ↦ by
        simp only [lin, xPart, wPart, Pi.add_apply, mulVec, dotProduct, mul_add,
          Finset.sum_add_distrib]
        ring)
      (fun k z₁ ↦ by
        have hx : xPart (k • z₁) = k • xPart z₁ := by
          ext a; simp only [xPart, Pi.smul_apply, smul_eq_mul]
        have hw : (fun uIdx ↦ wPart (k • z₁) (Fin.castAdd _ uIdx)) =
            k • (fun uIdx ↦ wPart z₁ (Fin.castAdd _ uIdx)) := by
          ext uIdx; simp only [wPart, Pi.smul_apply, smul_eq_mul]
        simp only [lin, hx, hw, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring) z
    exact congr_arg (· + c r) hlin
  have hu_aff : ∀ t : Fin H, ∃ (E : Matrix (Fin m) (Fin ((n + 1) + W)) ℝ),
      ∀ z : Fin ((n + 1) + W) → ℝ, getU (wPart z) t = E *ᵥ z := by
    intro t
    refine ⟨Matrix.of fun b col ↦ getU (wPart (Pi.single col 1)) t b, fun z ↦ ?_⟩
    ext b
    simp only [mulVec, dotProduct, Matrix.of_apply]
    exact linear_eq_dotProduct (fun y ↦ getU (wPart y) t b)
      (fun z₁ z₂ ↦ by simp only [getU, wPart, Pi.add_apply])
      (fun k z₁ ↦ by simp only [getU, wPart, Pi.smul_apply, smul_eq_mul]) z
  have hP_poly : IsMixedPolyhedron P_all := by
    have hreg_poly : IsMixedPolyhedron {z : Fin ((n + 1) + W) → ℝ |
        ∀ t : Fin H, stackStateInput (modeSeqState prob σ t.1 (xPart z) (getU (wPart z)))
          (getU (wPart z) t) ∈ prob.sys.jointRegions (σ t)} := by
      have hset : {z : Fin ((n + 1) + W) → ℝ |
          ∀ t : Fin H, stackStateInput (modeSeqState prob σ t.1 (xPart z) (getU (wPart z)))
            (getU (wPart z) t) ∈ prob.sys.jointRegions (σ t)} =
          ⋂ t : Fin H, {z | stackStateInput (modeSeqState prob σ t.1 (xPart z) (getU (wPart z)))
            (getU (wPart z) t) ∈ prob.sys.jointRegions (σ t)} := by ext z; simp
      rw [hset]
      refine isMixedPolyhedron_iInter_finset _ fun t ↦ ?_
      obtain ⟨Ex, dx, hEx⟩ := hstate_aff t.1
      obtain ⟨Eu, hEu⟩ := hu_aff t
      let Estack : Matrix (Fin (n + m)) (Fin ((n + 1) + W)) ℝ :=
        Matrix.of fun row col ↦
          Fin.addCases (m := n) (n := m) (fun a ↦ Ex a col) (fun b ↦ Eu b col) row
      have heq : {z : Fin ((n + 1) + W) → ℝ |
          stackStateInput (modeSeqState prob σ t.1 (xPart z) (getU (wPart z)))
            (getU (wPart z) t) ∈ prob.sys.jointRegions (σ t)} =
          {z | Estack *ᵥ z + stackStateInput dx 0 ∈ prob.sys.jointRegions (σ t)} := by
        ext z
        simp only [mem_ofPred_eq, hEx, hEu]
        have hvec : stackStateInput (Ex *ᵥ z + dx) (Eu *ᵥ z) =
            Estack *ᵥ z + stackStateInput dx 0 := by
          ext row
          refine Fin.addCases (m := n) (n := m) (fun a ↦ ?_) (fun b ↦ ?_) row <;>
            simp only [Estack, stackStateInput_castAdd, stackStateInput_natAdd, Pi.add_apply,
              Pi.zero_apply, add_zero, mulVec, dotProduct, Matrix.of_apply, Fin.addCases_left,
              Fin.addCases_right]
        rw [hvec]
      rw [heq]
      exact isMixedPolyhedron_preimage_affine
        ((isPolyhedralPartition_iff.mp prob.sys.partition_valid).2.1 (σ t))
        Estack (stackStateInput dx 0)
    have hterm_poly : IsMixedPolyhedron {z : Fin ((n + 1) + W) → ℝ |
        modeSeqState prob σ H (xPart z) (getU (wPart z)) = 0} := by
      obtain ⟨EH, dH, hEH⟩ := hstate_aff H
      let f : Fin n ⊕ Fin n → (Fin ((n + 1) + W) → ℝ) → ℝ := fun idx z ↦
        match idx with
        | Sum.inl i => (EH *ᵥ z) i
        | Sum.inr i => -((EH *ᵥ z) i)
      let b : Fin n ⊕ Fin n → ℝ := fun idx ↦
        match idx with
        | Sum.inl i => -dH i
        | Sum.inr i => dH i
      have heq : {z : Fin ((n + 1) + W) → ℝ |
          modeSeqState prob σ H (xPart z) (getU (wPart z)) = 0} =
          {z | ∀ idx, f idx z ≤ b idx} := by
        ext z
        simp only [mem_ofPred_eq, hEH, Sum.forall, f, b]
        rw [funext_iff]
        constructor
        · intro hi
          exact ⟨fun i ↦ by have := hi i; simp only [Pi.add_apply, Pi.zero_apply] at this; linarith,
            fun i ↦ by have := hi i; simp only [Pi.add_apply, Pi.zero_apply] at this; linarith⟩
        · rintro ⟨h1, h2⟩ i
          have := h1 i; have := h2 i; simp only [Pi.add_apply, Pi.zero_apply]; linarith
      rw [heq]
      exact isMixedPolyhedron_of_linear_le f b
        (fun idx z₁ z₂ ↦ by
          cases idx with
          | inl _ => simp only [f, mulVec_add, Pi.add_apply]
          | inr _ => simp only [f, mulVec_add, Pi.add_apply]; ring)
        (fun idx c z ↦ by
          cases idx with
          | inl _ => simp only [f, mulVec_smul, Pi.smul_apply, smul_eq_mul]
          | inr _ => simp only [f, mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring)
    have hzx_poly : IsMixedPolyhedron {z : Fin ((n + 1) + W) → ℝ |
        ∀ t : Fin H, ∀ i : Fin kX,
          (HyX *ᵥ (prob.Q *ᵥ modeSeqState prob σ t.1 (xPart z) (getU (wPart z))) +
            HzX *ᵥ getZX (wPart z) t) i ≤ 0} := by
      have hset : {z : Fin ((n + 1) + W) → ℝ | ∀ t : Fin H, ∀ i : Fin kX,
          (HyX *ᵥ (prob.Q *ᵥ modeSeqState prob σ t.1 (xPart z) (getU (wPart z))) +
            HzX *ᵥ getZX (wPart z) t) i ≤ 0} =
          ⋂ t : Fin H, {z | ∀ i : Fin kX,
            (HyX *ᵥ (prob.Q *ᵥ modeSeqState prob σ t.1 (xPart z) (getU (wPart z))) +
              HzX *ᵥ getZX (wPart z) t) i ≤ 0} := by ext z; simp
      rw [hset]
      refine isMixedPolyhedron_iInter_finset _ fun t ↦ ?_
      obtain ⟨Ex, dx, hEx⟩ := hstate_aff t.1
      let f (i : Fin kX) (z : Fin ((n + 1) + W) → ℝ) : ℝ :=
        (HyX *ᵥ (prob.Q *ᵥ (Ex *ᵥ z)) + HzX *ᵥ getZX (wPart z) t) i
      have heq : {z : Fin ((n + 1) + W) → ℝ | ∀ i : Fin kX,
          (HyX *ᵥ (prob.Q *ᵥ modeSeqState prob σ t.1 (xPart z) (getU (wPart z))) +
            HzX *ᵥ getZX (wPart z) t) i ≤ 0} =
          {z | ∀ i : Fin kX, f i z ≤ -((HyX *ᵥ (prob.Q *ᵥ dx)) i)} := by
        ext z
        simp only [mem_ofPred_eq, hEx]
        refine forall_congr' fun i ↦ ?_
        have hadd : (HyX *ᵥ (prob.Q *ᵥ (Ex *ᵥ z + dx)) + HzX *ᵥ getZX (wPart z) t) i =
            f i z + (HyX *ᵥ (prob.Q *ᵥ dx)) i := by
          simp only [f, mulVec_add, Pi.add_apply]; ring
        rw [hadd]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [heq]
      exact isMixedPolyhedron_of_linear_le f _
        (fun i z₁ z₂ ↦ by
          have hw : getZX (wPart (z₁ + z₂)) t =
              getZX (wPart z₁) t + getZX (wPart z₂) t := by
            ext b; simp only [getZX, wPart, Pi.add_apply]
          simp only [f, hw, mulVec_add, Pi.add_apply]; ring)
        (fun i c z ↦ by
          have hw : getZX (wPart (c • z)) t = c • getZX (wPart z) t := by
            ext b; simp only [getZX, wPart, Pi.smul_apply, smul_eq_mul]
          simp only [f, hw, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    have hzu_poly : IsMixedPolyhedron {z : Fin ((n + 1) + W) → ℝ |
        ∀ t : Fin H, ∀ i : Fin kU,
          (HyU *ᵥ (prob.R *ᵥ getU (wPart z) t) + HzU *ᵥ getZU (wPart z) t) i ≤ 0} := by
      have hset : {z : Fin ((n + 1) + W) → ℝ | ∀ t : Fin H, ∀ i : Fin kU,
          (HyU *ᵥ (prob.R *ᵥ getU (wPart z) t) + HzU *ᵥ getZU (wPart z) t) i ≤ 0} =
          ⋂ t : Fin H, {z | ∀ i : Fin kU,
            (HyU *ᵥ (prob.R *ᵥ getU (wPart z) t) + HzU *ᵥ getZU (wPart z) t) i ≤ 0} := by
        ext z; simp
      rw [hset]
      refine isMixedPolyhedron_iInter_finset _ fun t ↦ ?_
      let f (i : Fin kU) (z : Fin ((n + 1) + W) → ℝ) : ℝ :=
        (HyU *ᵥ (prob.R *ᵥ getU (wPart z) t) + HzU *ᵥ getZU (wPart z) t) i
      exact isMixedPolyhedron_of_linear_le f 0
        (fun i z₁ z₂ ↦ by
          have hu : getU (wPart (z₁ + z₂)) t = getU (wPart z₁) t + getU (wPart z₂) t := by
            ext b; simp only [getU, wPart, Pi.add_apply]
          have hz : getZU (wPart (z₁ + z₂)) t = getZU (wPart z₁) t + getZU (wPart z₂) t := by
            ext b; simp only [getZU, wPart, Pi.add_apply]
          simp only [f, hu, hz, mulVec_add, Pi.add_apply]; ring)
        (fun i c z ↦ by
          have hu : getU (wPart (c • z)) t = c • getU (wPart z) t := by
            ext b; simp only [getU, wPart, Pi.smul_apply, smul_eq_mul]
          have hz : getZU (wPart (c • z)) t = c • getZU (wPart z) t := by
            ext b; simp only [getZU, wPart, Pi.smul_apply, smul_eq_mul]
          simp only [f, hu, hz, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    have hcost_poly : IsMixedPolyhedron {z : Fin ((n + 1) + W) → ℝ |
        (∑ t : Fin H, (cX ⬝ᵥ getZX (wPart z) t + cU ⬝ᵥ getZU (wPart z) t)) ≤ tPart z} := by
      let f (_ : Unit) (z : Fin ((n + 1) + W) → ℝ) : ℝ :=
        (∑ t : Fin H, (cX ⬝ᵥ getZX (wPart z) t + cU ⬝ᵥ getZU (wPart z) t)) - tPart z
      have heq : {z : Fin ((n + 1) + W) → ℝ |
          (∑ t : Fin H, (cX ⬝ᵥ getZX (wPart z) t + cU ⬝ᵥ getZU (wPart z) t)) ≤ tPart z} =
          {z | ∀ u : Unit, f u z ≤ 0} := by
        ext z; simp only [mem_ofPred_eq, f]
        exact ⟨fun h _ ↦ sub_nonpos.mpr h, fun h ↦ sub_nonpos.mp (h ())⟩
      rw [heq]
      exact isMixedPolyhedron_of_linear_le f 0
        (fun _ z₁ z₂ ↦ by
          simp only [f, getZX, getZU, wPart, tPart, Pi.add_apply, dotProduct, mul_add,
            Finset.sum_add_distrib]
          ring)
        (fun _ c z ↦ by
          simp only [f, getZX, getZU, wPart, tPart, Pi.smul_apply, smul_eq_mul, dotProduct,
            mul_sub]
          simp only [Finset.mul_sum, mul_add]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ ?_ <;> ring)
    have hP_eq : P_all =
        {z : Fin ((n + 1) + W) → ℝ | ∀ t : Fin H,
          stackStateInput (modeSeqState prob σ t.1 (xPart z) (getU (wPart z)))
            (getU (wPart z) t) ∈ prob.sys.jointRegions (σ t)} ∩
        {z : Fin ((n + 1) + W) → ℝ |
          modeSeqState prob σ H (xPart z) (getU (wPart z)) = 0} ∩
        {z : Fin ((n + 1) + W) → ℝ | ∀ t : Fin H, ∀ i : Fin kX,
          (HyX *ᵥ (prob.Q *ᵥ modeSeqState prob σ t.1 (xPart z) (getU (wPart z))) +
            HzX *ᵥ getZX (wPart z) t) i ≤ 0} ∩
        {z : Fin ((n + 1) + W) → ℝ | ∀ t : Fin H, ∀ i : Fin kU,
          (HyU *ᵥ (prob.R *ᵥ getU (wPart z) t) + HzU *ᵥ getZU (wPart z) t) i ≤ 0} ∩
        {z : Fin ((n + 1) + W) → ℝ |
          (∑ t : Fin H, (cX ⬝ᵥ getZX (wPart z) t + cU ⬝ᵥ getZU (wPart z) t)) ≤ tPart z} := by
      ext z; simp only [P_all, mem_ofPred_eq, mem_inter_iff]; tauto
    rw [hP_eq]
    exact isMixedPolyhedron_inter
      (isMixedPolyhedron_inter
        (isMixedPolyhedron_inter (isMixedPolyhedron_inter hreg_poly hterm_poly) hzx_poly)
        hzu_poly)
      hcost_poly
  have hproj := isMixedPolyhedron_proj_fst hP_poly
  have hset_eq : {xt : Fin (n + 1) → ℝ | ∃ u : Fin H → (Fin m → ℝ),
      (∀ t : Fin H, stackStateInput (modeSeqState prob σ t.1 (Fin.init xt) u) (u t) ∈
        prob.sys.jointRegions (σ t)) ∧
      modeSeqState prob σ H (Fin.init xt) u = 0 ∧
      (∑ t : Fin H, stageCost prob.normType prob.Q prob.R
        (modeSeqState prob σ t.1 (Fin.init xt) u) (u t)) ≤ xt (Fin.last n)} =
      {xt : Fin (n + 1) → ℝ | ∃ w : Fin W → ℝ, stackStateInput xt w ∈ P_all} := by
    ext xt
    simp only [mem_ofPred_eq]
    have hx : ∀ w : Fin W → ℝ, xPart (stackStateInput xt w) = Fin.init xt := by
      intro w; ext a; exact stackStateInput_castAdd xt w a.castSucc
    have ht : ∀ w : Fin W → ℝ, tPart (stackStateInput xt w) = xt (Fin.last n) := by
      intro w; exact stackStateInput_castAdd xt w (Fin.last n)
    have hw : ∀ w : Fin W → ℝ, wPart (stackStateInput xt w) = w := by
      intro w; ext b; exact stackStateInput_natAdd xt w b
    constructor
    · rintro ⟨u, hreg, hterm, hcost⟩
      choose zx hzx_le hzx_eq using
        fun t : Fin H ↦ hattX (prob.Q *ᵥ modeSeqState prob σ t.1 (Fin.init xt) u)
      choose zu hzu_le hzu_eq using fun t : Fin H ↦ hattU (prob.R *ᵥ u t)
      let w : Fin W → ℝ :=
        Fin.addCases (m := H * m) (n := H * sDimX + H * sDimU)
          (fun uIdx ↦ u (finProdFinEquiv.symm uIdx).1 (finProdFinEquiv.symm uIdx).2)
          (Fin.addCases (m := H * sDimX) (n := H * sDimU)
            (fun zxIdx ↦ zx (finProdFinEquiv.symm zxIdx).1 (finProdFinEquiv.symm zxIdx).2)
            (fun zuIdx ↦ zu (finProdFinEquiv.symm zuIdx).1 (finProdFinEquiv.symm zuIdx).2))
      have hu_w : getU w = u := by
        ext t b; simp only [getU, w, Fin.addCases_left, Equiv.symm_apply_apply]
      have hzx_w : getZX w = zx := by
        ext t b; simp only [getZX, w, Fin.addCases_right, Fin.addCases_left, Equiv.symm_apply_apply]
      have hzu_w : getZU w = zu := by
        ext t b; simp only [getZU, w, Fin.addCases_right, Equiv.symm_apply_apply]
      refine ⟨w, ?_⟩
      simp only [P_all, mem_ofPred_eq, hx, ht, hw, hu_w, hzx_w, hzu_w]
      refine ⟨hreg, hterm, hzx_le, hzu_le, ?_⟩
      simpa [stageCost_def, hzx_eq, hzu_eq] using hcost
    · rintro ⟨w, hreg, hterm, hzx_le, hzu_le, hcost⟩
      simp only [hx, ht, hw] at hreg hterm hzx_le hzu_le hcost
      refine ⟨getU w, hreg, hterm, ?_⟩
      refine le_trans (Finset.sum_le_sum fun t _ ↦ add_le_add
        (hgeX _ _ (hzx_le t)) (hgeU _ _ (hzu_le t))) hcost
  rw [hset_eq]
  exact hproj

/-- Proposition 2, Part 2 (`\label{prop:PWA}`, lines 427–440): under Assumptions 1–4 and local
mode consistency on $\Omega_r$, for every $C \ge 0$ and every polyhedral subset
$S \subseteq \mathcal{X}_C$, the infinite-horizon optimal value function $J^\star_\infty$ is
piecewise affine on $S$. -/
theorem CitocProblem.prop2_part2_value_pwa {n m nQ mR : ℕ}
    (hn : 0 < n) (hnQ : 0 < nQ) (prob : CitocProblem n m nQ mR)
    (horig : prob.OriginEquilibrium) (wp : prob.WellPosed)
    (a3 : prob.Assumption3) (a4 : prob.Assumption4 a3.modeIdx)
    {r : ℝ} (hr : 0 < r)
    (hsel : ∀ x ∈ normBall prob.normType r, ∃ uBar : Fin m → ℝ,
      stackStateInput x uBar ∈ prob.sys.jointRegions a3.modeIdx ∧
      prob.sys.stateMat a3.modeIdx *ᵥ x + prob.sys.inputMat a3.modeIdx *ᵥ uBar = 0 ∧
      prob.deadbeatValue a3.modeIdx x = stageNorm prob.normType (prob.R *ᵥ uBar))
    (hmode : prob.ModeConsistentOnBall a3.modeIdx r)
    {C : ℝ} {S : Set (Fin n → ℝ)}
    (hS : IsPolyhedralSet S) (hSC : S ⊆ prob.sublevelSet wp C) :
    IsPiecewiseAffineOn (fun x ↦ ![wp.optValue x]) S := by
  let j := a3.modeIdx
  let eta := coercivityLambda prob.normType prob.Q * r
  have heta_pos : 0 < eta :=
    mul_pos (coercivityLambda_pos hn hnQ prob.normType wp.q_injective) hr
  let Nbar : ℕ := ⌊C / eta⌋₊
  let H : ℕ := Nbar + 1
  let σType := Fin H → Fin prob.sys.numRegions
  obtain ⟨K, ⟨eσ⟩⟩ := Finite.exists_equiv_fin σType
  let Epi (k : Fin K) : Set (Fin (n + 1) → ℝ) :=
    {xt | ∃ u : Fin H → (Fin m → ℝ),
      (∀ t : Fin H, stackStateInput (modeSeqState prob (eσ.symm k) t.1 (Fin.init xt) u) (u t) ∈
        prob.sys.jointRegions (eσ.symm k t)) ∧
      modeSeqState prob (eσ.symm k) H (Fin.init xt) u = 0 ∧
      (∑ t : Fin H, stageCost prob.normType prob.Q prob.R
        (modeSeqState prob (eσ.symm k) t.1 (Fin.init xt) u) (u t)) ≤ xt (Fin.last n)}
  have hEpi : ∀ k : Fin K, IsMixedPolyhedron (Epi k) :=
    fun k ↦ modeSeqEpigraph_isMixedPolyhedron prob (eσ.symm k)
  have hV_equiv : ∀ x₀ ∈ S, ∀ tval : ℝ,
      wp.optValue x₀ ≤ tval ↔ ∃ k : Fin K, Fin.snoc x₀ tval ∈ Epi k := by
    intro x₀ hx₀S tval
    have hx₀C := hSC hx₀S
    let xt₀ : Fin (n + 1) → ℝ := Fin.snoc x₀ tval
    have hinit_snoc : Fin.init xt₀ = x₀ := by ext a; simp [xt₀]
    have hlast_snoc : xt₀ (Fin.last n) = tval := by simp [xt₀]
    change wp.optValue x₀ ≤ tval ↔ ∃ k : Fin K, xt₀ ∈ Epi k
    constructor
    · intro hle
      let N := prob.firstEntryStep hn hnQ wp hx₀C.1 hr
      have hN_le_real : (N : ℝ) ≤ C / eta :=
        prob.prop2_part2_uniform_entry_bound hn hnQ wp hr hx₀C
      have hN_le : N ≤ Nbar := Nat.le_floor hN_le_real
      have hN_lt_H : N < H := Nat.lt_succ_of_le hN_le
      let xN := prob.sys.traj x₀ (wp.optInput x₀) N
      have hxN_ball : xN ∈ normBall prob.normType r :=
        firstEntryStep_mem hn hnQ prob wp hx₀C.1 hr
      obtain ⟨uBar, huBar_reg, huBar_db, _⟩ := hsel xN hxN_ball
      have heval_bar : prob.sys.eval xN uBar = 0 := by
        rw [prob.sys.eval_eq_of_mem huBar_reg, huBar_db, a3.offset_zero, add_zero]
      let uFin : Fin H → (Fin m → ℝ) := fun t ↦
        if t.1 < N then wp.optInput x₀ t.1 else if t.1 = N then uBar else 0
      let σ : σType := fun t ↦
        if hlt : t.1 < N then
          Classical.choose (mem_iUnion.mp (wp.opt_feasible x₀ hx₀C.1 t.1))
        else if t.1 = N then j
        else Classical.choose (mem_iUnion.mp horig.1)
      have hroll : ∀ s : ℕ, s ≤ H →
          modeSeqState prob σ s x₀ uFin =
            if s ≤ N then prob.sys.traj x₀ (wp.optInput x₀) s else 0 := by
        intro s hs
        induction s with
        | zero => simp [modeSeqState]
        | succ s ih =>
          have hslt : s < H := Nat.lt_of_succ_le hs
          dsimp [modeSeqState]
          simp only [hslt, ↓reduceDIte]
          rw [ih (Nat.le_of_lt hslt)]
          rcases lt_trichotomy s N with hlt | heq | hgt
          · have hs_le : s ≤ N := Nat.le_of_lt hlt
            have hs1_le : s + 1 ≤ N := Nat.succ_le_of_lt hlt
            simp only [hs_le, hs1_le, ↓reduceIte, σ, hlt, dite_true, uFin, PwaSystem.traj_succ]
            exact (prob.sys.eval_eq_of_mem
              (Classical.choose_spec (mem_iUnion.mp (wp.opt_feasible x₀ hx₀C.1 s)))).symm
          · subst heq
            have hs1_not : ¬ N + 1 ≤ N := by omega
            simp only [le_rfl, hs1_not, ↓reduceIte, σ, lt_irrefl, dite_false, uFin]
            rw [← prob.sys.eval_eq_of_mem huBar_reg]
            simpa [xN] using heval_bar
          · have hs_not : ¬ s ≤ N := by omega
            have hs1_not : ¬ s + 1 ≤ N := by omega
            have hlt_false : ¬ s < N := by omega
            have heq_false : ¬ s = N := by omega
            simp only [hs_not, hs1_not, ↓reduceIte, σ, hlt_false, heq_false, dite_false, uFin]
            have h0eval := prob.sys.eval_eq_of_mem
              (Classical.choose_spec (mem_iUnion.mp horig.1))
            rw [← h0eval, horig.2]
      have hreg : ∀ t : Fin H,
          stackStateInput (modeSeqState prob σ t.1 x₀ uFin) (uFin t) ∈
            prob.sys.jointRegions (σ t) := by
        intro t
        rw [hroll t.1 (Nat.le_of_lt t.2)]
        rcases lt_trichotomy t.1 N with hlt | heq | hgt
        · have ht_le : t.1 ≤ N := Nat.le_of_lt hlt
          simp only [ht_le, ↓reduceIte, σ, hlt, dite_true, uFin]
          exact Classical.choose_spec (mem_iUnion.mp (wp.opt_feasible x₀ hx₀C.1 t.1))
        · simp only [heq, le_rfl, ↓reduceIte, σ, lt_irrefl, uFin]
          simpa [xN] using huBar_reg
        · have ht_not : ¬ t.1 ≤ N := by omega
          have hlt_false : ¬ t.1 < N := by omega
          have heq_false : ¬ t.1 = N := by omega
          simp only [ht_not, ↓reduceIte, σ, hlt_false, heq_false, dite_false, uFin]
          exact Classical.choose_spec (mem_iUnion.mp horig.1)
      have htermH : modeSeqState prob σ H x₀ uFin = 0 := by
        rw [hroll H le_rfl]
        have hnot : ¬ H ≤ N := by omega
        simp [hnot]
      have hcost_le :
          (∑ t : Fin H, stageCost prob.normType prob.Q prob.R
            (modeSeqState prob σ t.1 x₀ uFin) (uFin t)) ≤ wp.optValue x₀ := by
        have hsum_opt := wp.opt_summable x₀ hx₀C.1
        rw [wp.opt_value_eq x₀ hx₀C.1, CitocProblem.trajCost_def,
          ← hsum_opt.sum_add_tsum_nat_add N]
        have hsplit : (∑ t : Fin H, stageCost prob.normType prob.Q prob.R
            (modeSeqState prob σ t.1 x₀ uFin) (uFin t)) =
            (∑ t ∈ Finset.range N, stageCost prob.normType prob.Q prob.R
              (prob.sys.traj x₀ (wp.optInput x₀) t) (wp.optInput x₀ t)) +
              stageCost prob.normType prob.Q prob.R xN uBar := by
          let uExt0 : ℕ → (Fin m → ℝ) := fun t ↦ if ht : t < H then uFin ⟨t, ht⟩ else 0
          have heq_sum : (∑ t : Fin H, stageCost prob.normType prob.Q prob.R
              (modeSeqState prob σ t.1 x₀ uFin) (uFin t)) =
              ∑ t ∈ Finset.range H, stageCost prob.normType prob.Q prob.R
                (modeSeqState prob σ t x₀ uFin) (uExt0 t) := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp [uExt0, t.2]
          rw [heq_sum]
          have hsub_range : Finset.range H =
              Finset.range (N + 1) ∪ (Finset.range H \ Finset.range (N + 1)) :=
            (Finset.union_sdiff_of_subset (Finset.range_mono (Nat.succ_le_of_lt hN_lt_H))).symm
          rw [hsub_range, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_range_succ]
          have hzero_tail : ∑ t ∈ Finset.range H \ Finset.range (N + 1),
              stageCost prob.normType prob.Q prob.R
                (modeSeqState prob σ t x₀ uFin) (uExt0 t) = 0 := by
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at ht
            have hnot : ¬ t ≤ N := by omega
            have hlt_false : ¬ t < N := by omega
            have heq_false : ¬ t = N := by omega
            rw [hroll t (Nat.le_of_lt ht.1)]
            simp [hnot, uExt0, ht.1, uFin, hlt_false, heq_false, stageCost_def]
          have hprefix : ∑ t ∈ Finset.range N,
              stageCost prob.normType prob.Q prob.R
                (modeSeqState prob σ t x₀ uFin) (uExt0 t) =
              ∑ t ∈ Finset.range N, stageCost prob.normType prob.Q prob.R
                (prob.sys.traj x₀ (wp.optInput x₀) t) (wp.optInput x₀ t) := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hlt := Finset.mem_range.mp ht
            have htH : t < H := lt_trans hlt hN_lt_H
            rw [hroll t (Nat.le_of_lt htH)]
            simp [Nat.le_of_lt hlt, uExt0, htH, uFin, hlt]
          have hmid : stageCost prob.normType prob.Q prob.R
              (modeSeqState prob σ N x₀ uFin) (uExt0 N) =
              stageCost prob.normType prob.Q prob.R xN uBar := by
            rw [hroll N (Nat.le_of_lt hN_lt_H)]
            simp [uExt0, hN_lt_H, uFin, xN]
          rw [hzero_tail, add_zero, hprefix, hmid]
        rw [hsplit]
        refine add_le_add_right ?_ _
        let uTail : ℕ → (Fin m → ℝ) := fun k ↦ wp.optInput x₀ (k + N)
        have htraj_shift : ∀ k : ℕ,
            prob.sys.traj x₀ (wp.optInput x₀) (k + N) = prob.sys.traj xN uTail k := by
          intro k
          induction k with
          | zero => simp [xN]
          | succ k ih =>
            have hadd : (k + 1) + N = (k + N) + 1 := by omega
            rw [hadd, PwaSystem.traj_succ, PwaSystem.traj_succ, ih]
        have hfeas_tail : prob.IsFeasible xN uTail := by
          intro k; rw [← htraj_shift k]; exact wp.opt_feasible x₀ hx₀C.1 (k + N)
        have hsum_tail : Summable fun k ↦
            stageCost prob.normType prob.Q prob.R (prob.sys.traj xN uTail k) (uTail k) := by
          have h1 := hsum_opt.comp_injective (add_left_injective N)
          refine h1.congr fun k ↦ ?_
          dsimp [Function.comp]; rw [htraj_shift k]
        have htail_eq :
            (∑' i : ℕ, stageCost prob.normType prob.Q prob.R
              (prob.sys.traj x₀ (wp.optInput x₀) (i + N)) (wp.optInput x₀ (i + N))) =
            prob.trajCost xN uTail := by
          rw [CitocProblem.trajCost_def]; refine tsum_congr fun k ↦ ?_; rw [htraj_shift k]
        rw [htail_eq, CitocProblem.trajCost_def, hsum_tail.tsum_eq_zero_add]
        have hterm1 : stageCost prob.normType prob.Q prob.R
            (prob.sys.traj xN uTail 1) (uTail 1) ≤
            ∑' k : ℕ, stageCost prob.normType prob.Q prob.R
              (prob.sys.traj xN uTail (k + 1)) (uTail (k + 1)) :=
          (hsum_tail.comp_injective (add_left_injective 1)).le_tsum 0 fun k _ ↦
            stageCost_nonneg _ _ _ _ _
        have hev0 := hmode xN hxN_ball (uTail 0) (hfeas_tail 0)
        have hopt := prob.lemma1_deadbeat_optimal a4 xN huBar_db (uTail 0)
        have h0 :
            stageNorm prob.normType
              (prob.Q *ᵥ (prob.sys.stateMat j *ᵥ xN + prob.sys.inputMat j *ᵥ uBar)) = 0 := by
          rw [huBar_db, mulVec_zero, stageNorm_zero]
        have htraj1 : prob.sys.traj xN uTail 1 =
            prob.sys.stateMat j *ᵥ xN + prob.sys.inputMat j *ᵥ uTail 0 := by
          simpa using hev0
        have hq1 : stageNorm prob.normType
            (prob.Q *ᵥ (prob.sys.stateMat j *ᵥ xN + prob.sys.inputMat j *ᵥ uTail 0)) ≤
            stageCost prob.normType prob.Q prob.R (prob.sys.traj xN uTail 1) (uTail 1) := by
          rw [htraj1]; exact le_add_of_nonneg_right (stageNorm_nonneg _ _)
        simp only [stageCost_def] at hterm1 hq1 ⊢
        simp only [PwaSystem.traj_zero]
        linarith
      refine ⟨eσ σ, ?_⟩
      simp only [Epi, mem_ofPred_eq, Equiv.symm_apply_apply, hinit_snoc, hlast_snoc]
      exact ⟨uFin, hreg, htermH, le_trans hcost_le hle⟩
    · rintro ⟨k, u, hreg, htermH, hcost_le⟩
      simp only [hinit_snoc, hlast_snoc] at hreg htermH hcost_le
      let σ := eσ.symm k
      let uExt : ℕ → (Fin m → ℝ) := fun t ↦ if ht : t < H then u ⟨t, ht⟩ else 0
      have htraj_ext : ∀ t : ℕ, H ≤ t → prob.sys.traj x₀ uExt t = 0 := by
        intro t ht
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
        induction d with
        | zero =>
          rw [add_zero, ← modeSeqState_eq_traj prob σ x₀ u hreg le_rfl]
          exact htermH
        | succ d ih =>
          rw [← add_assoc, PwaSystem.traj_succ, ih (by omega)]
          have hnot : ¬ H + d < H := by omega
          simp [uExt, hnot, horig.2]
      have hfeas_ext : prob.IsFeasible x₀ uExt := by
        intro t
        by_cases ht : t < H
        · rw [← modeSeqState_eq_traj prob σ x₀ u hreg (Nat.le_of_lt ht)]
          simp only [uExt, ht, dite_true]
          exact mem_iUnion.mpr ⟨σ ⟨t, ht⟩, hreg ⟨t, ht⟩⟩
        · push Not at ht
          rw [htraj_ext t ht]
          have hnot : ¬ t < H := not_lt.mpr ht
          simp [uExt, hnot, horig.1]
      have hterm0 : ∀ t : ℕ, t ∉ Finset.range H →
          stageCost prob.normType prob.Q prob.R (prob.sys.traj x₀ uExt t) (uExt t) = 0 := by
        intro t ht
        rw [Finset.mem_range, not_lt] at ht
        rw [htraj_ext t ht]
        have hnot : ¬ t < H := not_lt.mpr ht
        simp [stageCost_def, uExt, hnot]
      have hsum_ext : Summable fun t ↦
          stageCost prob.normType prob.Q prob.R (prob.sys.traj x₀ uExt t) (uExt t) :=
        summable_of_ne_finset_zero hterm0
      have hcost_ext : prob.trajCost x₀ uExt =
          ∑ t : Fin H, stageCost prob.normType prob.Q prob.R
            (modeSeqState prob σ t.1 x₀ u) (u t) := by
        rw [CitocProblem.trajCost_def, tsum_eq_sum hterm0, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← modeSeqState_eq_traj prob σ x₀ u hreg (Nat.le_of_lt t.2)]
        simp [uExt, t.2]
      have hopt_le := wp.opt_le x₀ hx₀C.1 uExt hfeas_ext hsum_ext
      linarith
  exact isPiecewiseAffineOn_of_mixedPolyhedra_epi hS hEpi hV_equiv

end Papers.arxiv_2608_19530
