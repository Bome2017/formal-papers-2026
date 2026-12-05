module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21069.GraphPotentialFinite

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Killed Transition Probabilities and Green's Function Bounds on Finite Exhaustions

This module relates truncated Markov chain transition probabilities `iterPF` on finite subsets
`F ⊆ C` to the finite Dirichlet Green's function `greenFin`, establishes the energy identity for
`extendFin`, and constructs finite exhaustions of connected components for `[KLW, Theorem 6.1]`
(used in Section 4 of Bartmann and Keller, *The complex property of the boundary operator on
simplicial complexes*, `arXiv:2605.21069`).

## Main declarations

- `Papers.arxiv_2605_21069.WeightedGraph.iterPF`,
  `Papers.arxiv_2605_21069.WeightedGraph.sum_iterPF_le_greenFin`,
  `Papers.arxiv_2605_21069.WeightedGraph.greenFin_le_tsum_iterP`,
  `Papers.arxiv_2605_21069.WeightedGraph.graphEnergy_extendFin`,
  `Papers.arxiv_2605_21069.WeightedGraph.exists_exhaustion_of_isConnectedComponent`.

## Source correspondence

- `Recurrence_26_05_19.tex`, Section 4 (lines 227–231, 245, 254, 308, 445), following Keller,
  Lenz, and Wojciechowski, *Graphs and Discrete Dirichlet Spaces*, Theorem 6.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2605_21069

open scoped Papers.arxiv_2605_21069

namespace WeightedGraph

variable {V : Type*} (G : WeightedGraph V)

/-- Killed `n`-step transition probabilities `P_F^n(x, y)` on a finite subset `F ⊆ C`. -/
def iterPF {C : Set V} (F : Finset C) : ℕ → F → F → ℝ
  | 0, x, y => by classical exact if x = y then 1 else 0
  | n + 1, x, y => ∑ z : F, iterPF F n x z * (G.b z.1.1 y.1.1 / G.deg z.1.1)

/-- Zero-step equation for `iterPF`. -/
theorem iterPF_zero {C : Set V} (F : Finset C) (x y : F) :
    G.iterPF F 0 x y = by classical exact if x = y then 1 else 0 := rfl

/-- Step equation for `iterPF`. -/
theorem iterPF_succ {C : Set V} (F : Finset C) (n : ℕ) (x y : F) :
    G.iterPF F (n + 1) x y =
      ∑ z : F, G.iterPF F n x z * (G.b z.1.1 y.1.1 / G.deg z.1.1) := rfl

/-- Nonnegativity of killed transition probabilities `iterPF`. -/
theorem iterPF_nonneg {C : Set V} (F : Finset C) (n : ℕ) (x y : F) :
    0 ≤ G.iterPF F n x y := by
  induction n generalizing x y with
  | zero =>
    classical
    simp only [iterPF]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [iterPF]
    exact Finset.sum_nonneg fun z _ ↦
      mul_nonneg (ih x z) (div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _))

/-- Monotonicity `iterPF F n x y ≤ iterP hC hnt n x.1 y.1`. -/
theorem iterPF_le_iterP {C : Set V} (hC : G.IsConnectedComponent C)
    (hnt : ¬ Subsingleton C) (F : Finset C) (n : ℕ) (x y : F) :
    G.iterPF F n x y ≤ G.iterP hC hnt n x.1 y.1 := by
  classical
  have : Countable C := G.countable_of_isConnectedComponent hC
  induction n generalizing x y with
  | zero =>
    simp only [iterPF, iterP_zero]
    by_cases h : x = y
    · subst h; simp
    · have h' : x.1 ≠ y.1 := fun heq ↦ h (Subtype.ext heq)
      simp [h, h']
  | succ n ih =>
    rw [iterPF, iterP_succ]
    have hs : Summable (fun z : C ↦ G.iterP hC hnt n x.1 z * (G.b z.1 y.1.1 / G.deg z.1)) := by
      refine Summable.of_nonneg_of_le
        (fun z ↦ mul_nonneg (G.iterP_nonneg hC hnt n x.1 z)
          (div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _)))
        (fun z ↦ ?_) (G.iterP_summable_and_tsum_eq_one hC hnt n x.1).1
      have hdeg := G.deg_pos_of_nontrivial hC hnt z.2
      have hle1 : G.b z.1 y.1.1 / G.deg z.1 ≤ 1 := by
        rw [div_le_one hdeg]
        exact Summable.le_tsum (G.b_summable z.1) y.1.1 (fun w _ ↦ G.b_nonneg z.1 w)
      exact mul_le_of_le_one_right (G.iterP_nonneg hC hnt n x.1 z) hle1
    calc
      ∑ z : F, G.iterPF F n x z * (G.b z.1.1 y.1.1 / G.deg z.1.1)
        ≤ ∑ z : F, G.iterP hC hnt n x.1 z.1 * (G.b z.1.1 y.1.1 / G.deg z.1.1) := by
          refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (ih x z) ?_
          exact div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _)
      _ = ∑ z ∈ Finset.univ.image (fun w : F ↦ w.1),
            G.iterP hC hnt n x.1 z * (G.b z.1 y.1.1 / G.deg z.1) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
      _ ≤ ∑' z : C, G.iterP hC hnt n x.1 z * (G.b z.1 y.1.1 / G.deg z.1) :=
          Summable.sum_le_tsum _ (fun z _ ↦ mul_nonneg (G.iterP_nonneg hC hnt n x.1 z)
            (div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _))) hs

/-- Lower bound `(deg(v₀) / m(v₀)) * greenFin F v₀ v₀ ≥ ∑_{n < N} iterPF F n v₀ v₀`. -/
theorem sum_iterPF_le_greenFin {C : Set V} (hC : G.IsConnectedComponent C)
    (hnt : ¬ Subsingleton C) (hinf : ¬ Finite C) (F : Finset C) (v₀ : F) (N : ℕ) :
    (∑ n ∈ Finset.range N, G.iterPF F n v₀ v₀) ≤
      (G.deg v₀.1.1 / G.m v₀.1.1) * G.greenFin hC hinf F v₀ v₀ := by
  classical
  have hsum_div_const : ∀ (a : F → ℝ) (d : ℝ), d ≠ 0 →
      (∑ y : F, a y / d) = (∑ y : F, a y) / d := by
    intro a d hd
    rw [eq_div_iff hd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ div_mul_cancel₀ _ hd
  let f : F → ℝ := fun x ↦ (G.deg v₀.1.1 / G.m v₀.1.1) * G.greenFin hC hinf F v₀ x
  have hf_nonneg : ∀ x : F, 0 ≤ f x := fun x ↦
    mul_nonneg (div_nonneg (G.deg_nonneg _) (G.m_pos _).le) (G.greenFin_nonneg hC hinf F v₀ x)
  have hf_eq : ∀ x : F, f x - ∑ y : F, (G.b x.1.1 y.1.1 / G.deg x.1.1) * f y =
      if x = v₀ then 1 else 0 := by
    intro x
    have hdeg := G.deg_pos_of_nontrivial hC hnt x.1.2
    have hL := G.finDirichletOp_greenFin hC hinf F v₀ x
    simp only [finDirichletOp_apply, killWeight_def] at hL
    have hsp :
        (∑ y : F, G.b x.1.1 y.1.1 * (G.greenFin hC hinf F v₀ x - G.greenFin hC hinf F v₀ y)) +
        (G.deg x.1.1 - ∑ y : F, G.b x.1.1 y.1.1) * G.greenFin hC hinf F v₀ x =
        G.deg x.1.1 * G.greenFin hC hinf F v₀ x -
          ∑ y : F, G.b x.1.1 y.1.1 * G.greenFin hC hinf F v₀ y := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    rw [hsp] at hL
    have hsum_y : (∑ y : F, (G.b x.1.1 y.1.1 / G.deg x.1.1) * f y) =
        ((∑ y : F, G.b x.1.1 y.1.1 * G.greenFin hC hinf F v₀ y) * G.deg v₀.1.1) /
          (G.deg x.1.1 * G.m v₀.1.1) := by
      rw [Finset.sum_mul, ← hsum_div_const _ _ (mul_ne_zero hdeg.ne' (G.m_pos v₀.1.1).ne')]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [f]
      ring
    have hfx : f x = ((G.deg x.1.1 * G.greenFin hC hinf F v₀ x) * G.deg v₀.1.1) /
        (G.deg x.1.1 * G.m v₀.1.1) := by
      dsimp [f]
      field_simp [hdeg.ne', (G.m_pos v₀.1.1).ne']
    rw [hfx, hsum_y, ← sub_div, ← sub_mul, hL]
    by_cases hx : x = v₀
    · subst hx
      simp only [↓reduceIte]
      field_simp [hdeg.ne', (G.m_pos x.1.1).ne']
    · simp [hx]
  have hiter : ∀ k : ℕ, ∀ x : F,
      f x = (∑ n ∈ Finset.range k, G.iterPF F n x v₀) + ∑ y : F, G.iterPF F k x y * f y := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [Finset.sum_eq_single x]
      · dsimp [iterPF]; simp
      · intro y _ hyx; dsimp [iterPF]; simp [Ne.symm hyx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    | succ k ih =>
      intro x
      rw [ih x, Finset.sum_range_succ, add_assoc]
      congr 1
      have hstep : (∑ y : F, G.iterPF F k x y * f y) =
          G.iterPF F k x v₀ + ∑ z : F, G.iterPF F (k + 1) x z * f z := by
        have h1 : (∑ y : F, G.iterPF F k x y * f y) =
            ∑ y : F, G.iterPF F k x y *
              ((if y = v₀ then (1 : ℝ) else 0) +
                ∑ z : F, (G.b y.1.1 z.1.1 / G.deg y.1.1) * f z) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          congr 1
          linarith [hf_eq y]
        rw [h1]
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single v₀]
          · simp
          · intro y _ hy; simp [hy]
          · intro hv; exact absurd (Finset.mem_univ v₀) hv
        · simp_rw [iterPF, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
      exact hstep
  have hN := hiter N v₀
  have hrem_nn : 0 ≤ ∑ y : F, G.iterPF F N v₀ y * f y :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.iterPF_nonneg F N v₀ y) (hf_nonneg y)
  have hv₀ : f v₀ = (G.deg v₀.1.1 / G.m v₀.1.1) * G.greenFin hC hinf F v₀ v₀ := rfl
  linarith

/-- Upper bound `(deg(v₀) / m(v₀)) * greenFin F v₀ v₀ ≤ ∑' n, iterP hC hnt n v₀.1 v₀.1` in the
transient case where `∑' n, P^n(v₀, v₀) < ∞`. -/
theorem greenFin_le_tsum_iterP {C : Set V} (hC : G.IsConnectedComponent C)
    (hnt : ¬ Subsingleton C) (hinf : ¬ Finite C) (F : Finset C) (v₀ : F)
    (hs : Summable (fun n : ℕ ↦ G.iterP hC hnt n v₀.1 v₀.1)) :
    (G.deg v₀.1.1 / G.m v₀.1.1) * G.greenFin hC hinf F v₀ v₀ ≤
      ∑' n : ℕ, G.iterP hC hnt n v₀.1 v₀.1 := by
  classical
  have hsum_div_const : ∀ (a : F → ℝ) (d : ℝ), d ≠ 0 →
      (∑ y : F, a y / d) = (∑ y : F, a y) / d := by
    intro a d hd
    rw [eq_div_iff hd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ div_mul_cancel₀ _ hd
  let μ : F → ℝ := fun x ↦ G.deg x.1.1
  let P : F → F → ℝ := fun x y ↦ G.b x.1.1 y.1.1 / G.deg x.1.1
  have hrev : ∀ n : ℕ, ∀ x y : F, μ x * G.iterPF F n x y = μ y * G.iterPF F n y x := by
    intro n
    induction n with
    | zero =>
      intro x y
      dsimp [iterPF]
      by_cases h : x = y
      · subst h; simp
      · have h' : y ≠ x := Ne.symm h
        simp [h, h']
    | succ n ih =>
      intro x y
      have hstep : ∀ k : ℕ, ∀ a b : F,
          G.iterPF F (k + 1) a b = ∑ z : F, P a z * G.iterPF F k z b := by
        intro k
        induction k with
        | zero =>
          intro a b
          dsimp [iterPF, P]
          rw [Finset.sum_eq_single a]
          · simp
          · intro z _ hza; simp [Ne.symm hza]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        | succ m ihm =>
          intro a b
          dsimp [iterPF]
          calc
            ∑ z : F, G.iterPF F (m + 1) a z * P z b
              = ∑ z : F, (∑ w : F, P a w * G.iterPF F m w z) * P z b := by
                  refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [ihm a z]
            _ = ∑ w : F, P a w * (∑ z : F, G.iterPF F m w z * P z b) := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  rw [Finset.sum_comm]
      rw [iterPF, hstep n y x, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hdegx := G.deg_pos_of_nontrivial hC hnt x.1.2
      have hdegy := G.deg_pos_of_nontrivial hC hnt y.1.2
      have hdegz := G.deg_pos_of_nontrivial hC hnt z.1.2
      have h1 : μ x * (G.iterPF F n x z * P z y) = (μ x * G.iterPF F n x z) * P z y := by ring
      rw [h1, ih x z]
      dsimp [μ, P]
      rw [G.b_symm y.1.1 z.1.1]
      field_simp [hdegx.ne', hdegy.ne', hdegz.ne']
  let h : ℕ → F → ℝ := fun N x ↦ ∑ n ∈ Finset.range N, G.iterPF F n x v₀
  have hL_eq : ∀ N : ℕ, ∀ x : F,
      G.finDirichletOp F (h N) x = μ x * ((if x = v₀ then 1 else 0) - G.iterPF F N x v₀) := by
    intro N x
    have hdegx := G.deg_pos_of_nontrivial hC hnt x.1.2
    simp only [finDirichletOp_apply, killWeight_def]
    have hsp : (∑ y : F, G.b x.1.1 y.1.1 * (h N x - h N y)) +
        (G.deg x.1.1 - ∑ y : F, G.b x.1.1 y.1.1) * h N x =
        μ x * (h N x - ∑ y : F, P x y * h N y) := by
      dsimp [μ, P]
      have hdiv : (∑ y : F, G.b x.1.1 y.1.1 / G.deg x.1.1 * h N y) =
          (∑ y : F, G.b x.1.1 y.1.1 * h N y) / G.deg x.1.1 := by
        rw [← hsum_div_const _ _ hdegx.ne']
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [show (∑ y ∈ F.attach, G.b x.1.1 y.1.1 / G.deg x.1.1 * h N y) =
          (∑ y ∈ F.attach, G.b x.1.1 y.1.1 * h N y) / G.deg x.1.1 from hdiv]
      field_simp [hdegx.ne']
      ring
    rw [hsp]
    congr 1
    have hPh : (∑ y : F, P x y * h N y) = ∑ n ∈ Finset.range N, G.iterPF F (n + 1) x v₀ := by
      dsimp [h]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hstep_n : μ x * (∑ y : F, P x y * G.iterPF F n y v₀) =
          μ x * G.iterPF F (n + 1) x v₀ := by
        have h1 : (∑ y : F, P x y * G.iterPF F n y v₀) =
            ∑ y : F, (G.b x.1.1 y.1.1 / G.deg x.1.1) * (μ v₀ * G.iterPF F n v₀ y / μ y) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hdegy := G.deg_pos_of_nontrivial hC hnt y.1.2
          have hr := hrev n y v₀
          have hq : G.iterPF F n y v₀ = μ v₀ * G.iterPF F n v₀ y / μ y := by
            dsimp [μ] at hr ⊢
            rw [eq_div_iff hdegy.ne', mul_comm]
            exact hr
          rw [hq]
        rw [h1, hrev (n + 1) x v₀, iterPF, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hdegy := G.deg_pos_of_nontrivial hC hnt y.1.2
        dsimp [μ, P]
        rw [G.b_symm x.1.1 y.1.1]
        field_simp [hdegx.ne', hdegy.ne']
      exact mul_left_cancel₀ hdegx.ne' hstep_n
    rw [hPh]
    dsimp [h]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun n ↦ G.iterPF F n x v₀) N]
    dsimp [iterPF]
  have hE_bound : ∀ N : ℕ, G.finEnergy F (h N) ≤ μ v₀ * (∑' n : ℕ, G.iterP hC hnt n v₀.1 v₀.1) := by
    intro N
    rw [← G.sum_mul_finDirichletOp_self]
    simp_rw [hL_eq]
    calc
      ∑ x : F, h N x * (μ x * ((if x = v₀ then 1 else 0) - G.iterPF F N x v₀))
        ≤ ∑ x : F, h N x * (μ x * (if x = v₀ then 1 else 0)) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (G.deg_nonneg _))
            (Finset.sum_nonneg fun n _ ↦ G.iterPF_nonneg F n x v₀)
          linarith [G.iterPF_nonneg F N x v₀]
      _ = h N v₀ * μ v₀ := by
          rw [Finset.sum_eq_single v₀]
          · simp
          · intro x _ hx; simp [hx]
          · intro hv; exact absurd (Finset.mem_univ v₀) hv
      _ ≤ μ v₀ * (∑' n : ℕ, G.iterP hC hnt n v₀.1 v₀.1) := by
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (G.deg_nonneg _)
          calc
            h N v₀ ≤ ∑ n ∈ Finset.range N, G.iterP hC hnt n v₀.1 v₀.1 :=
              Finset.sum_le_sum fun n _ ↦ G.iterPF_le_iterP hC hnt F n v₀ v₀
            _ ≤ ∑' n : ℕ, G.iterP hC hnt n v₀.1 v₀.1 :=
              Summable.sum_le_tsum _ (fun n _ ↦ G.iterP_nonneg hC hnt n v₀.1 v₀.1) hs
  have h_summable : ∀ x : F, Summable (fun n : ℕ ↦ G.iterPF F n x v₀) := by
    intro x
    obtain ⟨xb, hxb⟩ := G.exists_boundary_vertex hC hinf F ⟨x.1, x.2⟩
    rcases hC with ⟨r, _, hCeq⟩
    have hreach : G.Reachable x.1.1 xb.1.1 :=
      G.reachable_trans (G.reachable_symm (by simpa [hCeq] using x.1.2))
        (by simpa [hCeq] using xb.1.2)
    have hind : ∀ u : V, G.Reachable u xb.1.1 →
        ∀ hu : u ∈ C, ∀ huF : (⟨u, hu⟩ : C) ∈ F,
        ∃ c : ℝ, 0 < c ∧ ∀ v : F → ℝ, c * v ⟨⟨u, hu⟩, huF⟩ ^ 2 ≤ G.finEnergy F v := by
      intro u huw
      induction huw using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro hu huF
        refine ⟨G.killWeight F xb, hxb, fun v ↦ ?_⟩
        have heq : (⟨⟨xb.1.1, hu⟩, huF⟩ : F) = xb := Subtype.ext (Subtype.ext rfl)
        rw [heq, finEnergy_def]
        have h1nn : 0 ≤ (1 / 2 : ℝ) * ∑ a : F, ∑ b : F, G.b a.1.1 b.1.1 * (v a - v b) ^ 2 :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
            mul_nonneg (G.b_nonneg _ _) (sq_nonneg _))
        have hle := Finset.single_le_sum
          (fun a (_ : a ∈ Finset.univ) ↦ mul_nonneg (G.killWeight_nonneg F a) (sq_nonneg (v a)))
          (Finset.mem_univ xb)
        linarith
      | @head u a hua haw ih =>
        intro hu huF
        have hur : G.Reachable r u := by simpa [hCeq] using hu
        have haC : a ∈ C := by
          rw [hCeq]
          exact Relation.ReflTransGen.tail hur hua
        have hua_pos : 0 < G.b u a := hua
        by_cases haF : (⟨a, haC⟩ : C) ∈ F
        · obtain ⟨ca, hca, hbound_a⟩ := ih haC haF
          let yu : F := ⟨⟨u, hu⟩, huF⟩
          let ya : F := ⟨⟨a, haC⟩, haF⟩
          refine ⟨min ((1 / 8 : ℝ) * G.b u a) (ca / 4),
            lt_min (mul_pos (by norm_num) hua_pos) (div_pos hca (by norm_num)), fun v ↦ ?_⟩
          have hedge_le : (1 / 2 : ℝ) * (G.b u a * (v yu - v ya) ^ 2) ≤ G.finEnergy F v := by
            rw [finEnergy_def]
            have h2nn : 0 ≤ ∑ q : F, G.killWeight F q * v q ^ 2 :=
              Finset.sum_nonneg fun q _ ↦ mul_nonneg (G.killWeight_nonneg F q) (sq_nonneg _)
            have hsingle1 := Finset.single_le_sum
              (f := fun q : F ↦ ∑ q' : F, G.b q.1.1 q'.1.1 * (v q - v q') ^ 2)
              (fun q _ ↦ Finset.sum_nonneg fun q' _ ↦
                mul_nonneg (G.b_nonneg _ _) (sq_nonneg (v q - v q')))
              (Finset.mem_univ yu)
            have hsingle2 := Finset.single_le_sum
              (f := fun q' : F ↦ G.b yu.1.1 q'.1.1 * (v yu - v q') ^ 2)
              (fun q' _ ↦ mul_nonneg (G.b_nonneg _ _) (sq_nonneg (v yu - v q')))
              (Finset.mem_univ ya)
            linarith
          have hsq : v yu ^ 2 ≤ 2 * (v yu - v ya) ^ 2 + 2 * v ya ^ 2 := by
            nlinarith [sq_nonneg (v yu - 2 * v ya)]
          set c := min ((1 / 8 : ℝ) * G.b u a) (ca / 4)
          have hc1 : c ≤ (1 / 8 : ℝ) * G.b u a := min_le_left _ _
          have hc2 : c ≤ ca / 4 := min_le_right _ _
          have hc0 : 0 ≤ c :=
            le_min (mul_nonneg (by norm_num) hua_pos.le) (div_nonneg hca.le (by norm_num))
          calc
            c * v yu ^ 2 ≤ c * (2 * (v yu - v ya) ^ 2 + 2 * v ya ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hc0
            _ = 2 * c * (v yu - v ya) ^ 2 + 2 * c * v ya ^ 2 := by ring
            _ ≤ (1 / 4 : ℝ) * (G.b u a * (v yu - v ya) ^ 2) + (ca / 2) * v ya ^ 2 := by
              nlinarith [sq_nonneg (v yu - v ya), sq_nonneg (v ya)]
            _ ≤ (1 / 2 : ℝ) * G.finEnergy F v + (1 / 2 : ℝ) * G.finEnergy F v := by
              have hfin_nn := G.finEnergy_nonneg F v
              linarith [hedge_le, hbound_a v]
            _ = G.finEnergy F v := by ring
        · let yu : F := ⟨⟨u, hu⟩, huF⟩
          refine ⟨G.b u a, hua_pos, fun v ↦ ?_⟩
          have hkill_ge : G.b u a ≤ G.killWeight F yu := by
            rw [killWeight_def, deg_def, le_sub_iff_add_le]
            have hinj : Function.Injective (fun y : F ↦ y.1.1) := fun p q hp ↦
              Subtype.ext (Subtype.ext hp)
            have hsum : (∑ y : F, G.b u y.1.1) =
                ∑ q ∈ Finset.univ.image (fun y : F ↦ y.1.1), G.b u q := by
              rw [Finset.sum_image (fun p _ q _ hp ↦ hinj hp)]
            rw [hsum]
            have ha_notMem : a ∉ Finset.univ.image (fun y : F ↦ y.1.1) := by
              simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              intro y hy
              exact haF (hy ▸ y.2)
            calc
              G.b u a + ∑ q ∈ Finset.univ.image (fun y : F ↦ y.1.1), G.b u q
                = ∑ q ∈ insert a (Finset.univ.image (fun y : F ↦ y.1.1)), G.b u q := by
                    rw [Finset.sum_insert ha_notMem]
              _ ≤ ∑' q : V, G.b u q :=
                    Summable.sum_le_tsum _ (fun q _ ↦ G.b_nonneg u q) (G.b_summable u)
          rw [finEnergy_def]
          have h1nn : 0 ≤ (1 / 2 : ℝ) * ∑ p : F, ∑ q : F, G.b p.1.1 q.1.1 * (v p - v q) ^ 2 :=
            mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
              mul_nonneg (G.b_nonneg _ _) (sq_nonneg _))
          have hle := Finset.single_le_sum
            (f := fun p : F ↦ G.killWeight F p * v p ^ 2)
            (fun p _ ↦ mul_nonneg (G.killWeight_nonneg F p) (sq_nonneg (v p)))
            (Finset.mem_univ yu)
          nlinarith [sq_nonneg (v yu)]
    obtain ⟨c0, hc0, hbound0⟩ := hind x.1.1 hreach x.1.2 x.2
    have hC' : G.IsConnectedComponent C := ⟨r, ‹_›, hCeq⟩
    let B : ℝ := Real.sqrt (μ v₀ * (∑' n : ℕ, G.iterP hC' hnt n v₀.1 v₀.1) / c0) + 1
    refine summable_of_sum_range_le (c := B) (fun n ↦ G.iterPF_nonneg F n x v₀) (fun N ↦ ?_)
    have hM := (hbound0 (h N)).trans (hE_bound N)
    have hrhs_nn : 0 ≤ μ v₀ * (∑' n : ℕ, G.iterP hC' hnt n v₀.1 v₀.1) :=
      mul_nonneg (G.deg_nonneg _) (tsum_nonneg fun n ↦ G.iterP_nonneg hC' hnt n v₀.1 v₀.1)
    have hx_eq : (⟨⟨x.1.1, x.1.2⟩, x.2⟩ : F) = x := rfl
    dsimp [h, B] at hM ⊢
    simp only [hx_eq] at hM
    set R := Real.sqrt (μ v₀ * (∑' n : ℕ, G.iterP hC' hnt n v₀.1 v₀.1) / c0)
    set Ssum := ∑ i ∈ Finset.range N, G.iterPF F i x v₀
    by_contra! hlt
    have hRS : R < Ssum := by linarith
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hsq : R ^ 2 < Ssum ^ 2 := by nlinarith
    have hmul : c0 * R ^ 2 < c0 * Ssum ^ 2 := mul_lt_mul_of_pos_left hsq hc0
    have hRsq : R ^ 2 = μ v₀ * (∑' n : ℕ, G.iterP hC' hnt n v₀.1 v₀.1) / c0 :=
      Real.sq_sqrt (div_nonneg hrhs_nn hc0.le)
    rw [hRsq, mul_div_cancel₀ _ hc0.ne'] at hmul
    linarith
  let hlim : F → ℝ := fun x ↦ ∑' n : ℕ, G.iterPF F n x v₀
  have hlim_eq : ∀ x : F, hlim x - ∑ y : F, P x y * hlim y = if x = v₀ then 1 else 0 := by
    intro x
    have hsum_tend : Tendsto (fun N ↦ ∑ y : F, P x y * h N y) atTop
        (𝓝 (∑ y : F, P x y * hlim y)) := by
      generalize (Finset.univ : Finset F) = s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (((h_summable a).hasSum.tendsto_sum_nat).const_mul (P x a)).add ih
    have ht : Tendsto (fun N ↦ h N x - ∑ y : F, P x y * h N y) atTop
        (𝓝 (hlim x - ∑ y : F, P x y * hlim y)) :=
      ((h_summable x).hasSum.tendsto_sum_nat).sub hsum_tend
    have ht2 : Tendsto (fun N ↦ (if x = v₀ then (1 : ℝ) else 0) - G.iterPF F N x v₀) atTop
        (𝓝 (if x = v₀ then 1 else 0)) := by
      simpa using tendsto_const_nhds.sub (h_summable x).tendsto_atTop_zero
    have heq_fn : (fun N ↦ h N x - ∑ y : F, P x y * h N y) =
        fun N ↦ (if x = v₀ then (1 : ℝ) else 0) - G.iterPF F N x v₀ := by
      ext N
      have hdegx := G.deg_pos_of_nontrivial hC hnt x.1.2
      have h1 := hL_eq N x
      simp only [finDirichletOp_apply, killWeight_def] at h1
      have hsp : (∑ y : F, G.b x.1.1 y.1.1 * (h N x - h N y)) +
          (G.deg x.1.1 - ∑ y : F, G.b x.1.1 y.1.1) * h N x =
          μ x * (h N x - ∑ y : F, P x y * h N y) := by
        dsimp [μ, P]
        have hdiv : (∑ y : F, G.b x.1.1 y.1.1 / G.deg x.1.1 * h N y) =
            (∑ y : F, G.b x.1.1 y.1.1 * h N y) / G.deg x.1.1 := by
          rw [← hsum_div_const _ _ hdegx.ne']
          refine Finset.sum_congr rfl fun y _ ↦ by ring
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [show (∑ y ∈ F.attach, G.b x.1.1 y.1.1 / G.deg x.1.1 * h N y) =
            (∑ y ∈ F.attach, G.b x.1.1 y.1.1 * h N y) / G.deg x.1.1 from hdiv]
        field_simp [hdegx.ne']
        ring
      rw [hsp] at h1
      exact mul_left_cancel₀ hdegx.ne' h1
    rw [heq_fn] at ht
    exact tendsto_nhds_unique ht ht2
  have hfg_eq : (fun x : F ↦ (G.deg v₀.1.1 / G.m v₀.1.1) * G.greenFin hC hinf F v₀ x) = hlim := by
    apply G.finDirichletOp_injective hC hinf F
    change G.finDirichletOp F ((G.deg v₀.1.1 / G.m v₀.1.1) • G.greenFin hC hinf F v₀) =
      G.finDirichletOp F hlim
    rw [_root_.map_smul]
    ext x
    have hdegx := G.deg_pos_of_nontrivial hC hnt x.1.2
    simp only [Pi.smul_apply, smul_eq_mul, G.finDirichletOp_greenFin hC hinf F v₀ x]
    have hL_hlim : G.finDirichletOp F hlim x = μ x * (if x = v₀ then 1 else 0) := by
      simp only [finDirichletOp_apply, killWeight_def]
      have hdiv : (∑ y : F, G.b x.1.1 y.1.1 / G.deg x.1.1 * hlim y) =
          (∑ y : F, G.b x.1.1 y.1.1 * hlim y) / G.deg x.1.1 := by
        rw [← hsum_div_const _ _ hdegx.ne']
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      have hsp : (∑ y : F, G.b x.1.1 y.1.1 * (hlim x - hlim y)) +
          (G.deg x.1.1 - ∑ y : F, G.b x.1.1 y.1.1) * hlim x =
          μ x * (hlim x - ∑ y : F, P x y * hlim y) := by
        dsimp [μ, P]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [show (∑ y ∈ F.attach, G.b x.1.1 y.1.1 / G.deg x.1.1 * hlim y) =
            (∑ y ∈ F.attach, G.b x.1.1 y.1.1 * hlim y) / G.deg x.1.1 from hdiv]
        field_simp [hdegx.ne']
        ring
      rw [hsp, hlim_eq x]
    rw [hL_hlim]
    dsimp [μ]
    by_cases hx : x = v₀ <;> simp [hx, div_mul_cancel₀ _ (G.m_pos v₀.1.1).ne']
  have hv₀_eq : (G.deg v₀.1.1 / G.m v₀.1.1) * G.greenFin hC hinf F v₀ v₀ = hlim v₀ :=
    congrFun hfg_eq v₀
  rw [hv₀_eq]
  exact Summable.tsum_le_tsum (fun n ↦ G.iterPF_le_iterP hC hnt F n v₀ v₀) (h_summable v₀) hs

/-- Graph energy of `extendFin F v` equals `ENNReal.ofReal (finEnergy F v)`. -/
theorem graphEnergy_extendFin {C : Set V} (F : Finset C) (v : F → ℝ) :
    G.graphEnergy (fun x ↦ (extendFin F v x : ℂ)) = ENNReal.ofReal (G.finEnergy F v) := by
  classical
  let S : Finset V := Finset.univ.image (fun x : F ↦ x.1.1)
  have hinj : Function.Injective (fun x : F ↦ x.1.1) := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hzero : ∀ z : V, z ∉ S → extendFin F v z = 0 := by
    intro z hz
    have hnot : ¬ ∃ hC' : z ∈ C, (⟨z, hC'⟩ : C) ∈ F := fun ⟨hC', hF'⟩ ↦
      hz (Finset.mem_image.mpr ⟨⟨⟨z, hC'⟩, hF'⟩, Finset.mem_univ _, rfl⟩)
    exact extendFin_apply_notMem F v hnot
  have hterm_real : ∀ a b : V,
      G.b a b * ‖(extendFin F v a : ℂ) - (extendFin F v b : ℂ)‖ ^ 2 =
        G.b a b * (extendFin F v a - extendFin F v b) ^ 2 := by
    intro a b
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs_all : Summable (fun p : V × V ↦
      G.b p.1 p.2 * (extendFin F v p.1 - extendFin F v p.2) ^ 2) := by
    have h1 : Summable (fun p : V × V ↦
        if p.1 ∈ S then G.b p.1 p.2 * (extendFin F v p.1 - extendFin F v p.2) ^ 2 else 0) := by
      have hind1 : (fun p : V × V ↦
          if p.1 ∈ S then G.b p.1 p.2 * (extendFin F v p.1 - extendFin F v p.2) ^ 2 else 0) =
        ((S : Set V) ×ˢ (Set.univ : Set V)).indicator
          (fun p : V × V ↦ G.b p.1 p.2 * (extendFin F v p.1 - extendFin F v p.2) ^ 2) := by
        ext ⟨a, b⟩
        by_cases ha : a ∈ S <;> simp [ha]
      rw [hind1, ← summable_subtype_iff_indicator]
      have hprod : Summable (fun p : S × V ↦
          G.b p.1.1 p.2 * (extendFin F v p.1.1 - extendFin F v p.2) ^ 2) := by
        rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (G.b_nonneg _ _) (sq_nonneg _))]
        refine ⟨fun a ↦ ?_,
          summable_of_ne_finset_zero (s := Finset.univ) fun x hx ↦ absurd (Finset.mem_univ x) hx⟩
        let M : ℝ := |extendFin F v a.1| +
          Finset.univ.sup' ⟨a, Finset.mem_univ a⟩ (fun q : S ↦ |extendFin F v q.1|)
        refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (G.b_nonneg _ _) (sq_nonneg _))
          (fun b ↦ ?_) ((G.b_summable a.1).mul_left (M ^ 2))
        rw [mul_comm (M ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (G.b_nonneg _ _)
        have hb_le : |extendFin F v b| ≤
            Finset.univ.sup' ⟨a, Finset.mem_univ a⟩ (fun q : S ↦ |extendFin F v q.1|) := by
          by_cases hb : b ∈ S
          · exact Finset.le_sup' (fun q : S ↦ |extendFin F v q.1|) (Finset.mem_univ ⟨b, hb⟩)
          · rw [hzero b hb, abs_zero]
            exact le_trans (abs_nonneg _)
              (Finset.le_sup' (fun q : S ↦ |extendFin F v q.1|) (Finset.mem_univ a))
        have habs : |extendFin F v a.1 - extendFin F v b| ≤ M :=
          (abs_sub _ _).trans (add_le_add le_rfl hb_le)
        nlinarith [abs_nonneg (extendFin F v a.1 - extendFin F v b),
          sq_abs (extendFin F v a.1 - extendFin F v b)]
      exact hprod.comp_injective (fun (p q : (S : Set V) ×ˢ (Set.univ : Set V))
        (h : (⟨⟨p.1.1, p.2.1⟩, p.1.2⟩ : S × V) = ⟨⟨q.1.1, q.2.1⟩, q.1.2⟩) ↦
        Subtype.ext (Prod.ext
          (congrArg (fun z : S × V ↦ z.1.1) h)
          (congrArg (fun z : S × V ↦ z.2) h)))
    have h2 : Summable (fun p : V × V ↦
        if p.2 ∈ S then G.b p.1 p.2 * (extendFin F v p.1 - extendFin F v p.2) ^ 2 else 0) := by
      have hswap := (Equiv.prodComm V V).summable_iff.mpr h1
      refine hswap.congr fun ⟨a, b⟩ ↦ ?_
      change (if b ∈ S then G.b b a * (extendFin F v b - extendFin F v a) ^ 2 else 0) =
        (if b ∈ S then G.b a b * (extendFin F v a - extendFin F v b) ^ 2 else 0)
      by_cases hb : b ∈ S
      · simp only [hb, ↓reduceIte, G.b_symm b a]
        ring
      · simp [hb]
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (G.b_nonneg _ _) (sq_nonneg _))
      (fun ⟨a, b⟩ ↦ ?_) (h1.add h2)
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp only [ha, hb, ↓reduceIte]
      linarith [mul_nonneg (G.b_nonneg a b) (sq_nonneg (extendFin F v a - extendFin F v b))]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb, hzero]
  let SS : Set (V × V) := (S ×ˢ S : Finset (V × V))
  have htsum_eq : (∑' p : V × V, G.b p.1 p.2 * (extendFin F v p.1 - extendFin F v p.2) ^ 2) =
      2 * G.finEnergy F v := by
    rw [← Summable.sum_add_tsum_compl (s := S ×ˢ S) hs_all]
    have hdiag_sum : (∑ p ∈ S ×ˢ S, G.b p.1 p.2 * (extendFin F v p.1 - extendFin F v p.2) ^ 2) =
        ∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y) ^ 2 := by
      rw [Finset.sum_product]
      dsimp [S]
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [extendFin_apply_mem, extendFin_apply_mem]
    have hcompl_sum : (∑' p : (SSᶜ : Set (V × V)),
        G.b p.1.1 p.1.2 * (extendFin F v p.1.1 - extendFin F v p.1.2) ^ 2) =
        2 * ∑ x : F, G.killWeight F x * v x ^ 2 := by
      rw [tsum_subtype (s := SSᶜ)
        (fun q : V × V ↦ G.b q.1 q.2 * (extendFin F v q.1 - extendFin F v q.2) ^ 2)]
      have hsplit_ind : ∀ p : V × V,
          (SSᶜ : Set (V × V)).indicator
            (fun q : V × V ↦ G.b q.1 q.2 * (extendFin F v q.1 - extendFin F v q.2) ^ 2) p =
          (if p.1 ∈ S ∧ p.2 ∉ S then G.b p.1 p.2 * extendFin F v p.1 ^ 2 else 0) +
          (if p.2 ∈ S ∧ p.1 ∉ S then G.b p.2 p.1 * extendFin F v p.2 ^ 2 else 0) := by
        intro ⟨a, b⟩
        simp only [SS, Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_product]
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, hzero, G.b_symm a b]
      have hs_half : Summable (fun p : V × V ↦
          if p.1 ∈ S ∧ p.2 ∉ S then G.b p.1 p.2 * extendFin F v p.1 ^ 2 else 0) := by
        refine Summable.of_nonneg_of_le
          (fun _ ↦ by split_ifs <;> [exact mul_nonneg (G.b_nonneg _ _) (sq_nonneg _); exact le_rfl])
          (fun ⟨a, b⟩ ↦ ?_) hs_all
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · simp only [ha, hb]
          rw [ite_eq_right (by decide)]
          exact mul_nonneg (G.b_nonneg a b) (sq_nonneg _)
        · simp only [ha, hb, not_false_eq_true, and_self, ↓reduceIte, hzero b hb, sub_zero, le_rfl]
        · simp only [ha, hb, false_and, ↓reduceIte]
          exact mul_nonneg (G.b_nonneg a b) (sq_nonneg _)
        · simp only [ha, hb, false_and, ↓reduceIte, hzero a ha, hzero b hb, sub_self, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, le_rfl]
      have hs_half2 : Summable (fun p : V × V ↦
          if p.2 ∈ S ∧ p.1 ∉ S then G.b p.2 p.1 * extendFin F v p.2 ^ 2 else 0) := by
        have hsw := (Equiv.prodComm V V).summable_iff.mpr hs_half
        refine hsw.congr fun ⟨a, b⟩ ↦ by simp [and_comm]
      simp_rw [hsplit_ind]
      rw [Summable.tsum_add hs_half hs_half2]
      have hhalf_eq : (∑' p : V × V,
          if p.1 ∈ S ∧ p.2 ∉ S then G.b p.1 p.2 * extendFin F v p.1 ^ 2 else 0) =
          ∑ x : F, G.killWeight F x * v x ^ 2 := by
        rw [Summable.tsum_prod' hs_half
          (fun a ↦ hs_half.comp_injective (fun b₁ b₂ h ↦ (Prod.mk.inj h).2))]
        have houter : ∀ a : V,
            (∑' b : V, if a ∈ S ∧ b ∉ S then G.b a b * extendFin F v a ^ 2 else 0) =
            if ha : a ∈ S then
              (∑' b : V, if b ∉ S then G.b a b else 0) * extendFin F v a ^ 2
            else 0 := by
          intro a
          by_cases ha : a ∈ S
          · simp only [ha, true_and, ↓reduceDIte]
            rw [← tsum_mul_right]
            refine tsum_congr fun b ↦ by by_cases hb : b ∈ S <;> simp [hb]
          · simp [ha]
        simp_rw [houter]
        rw [tsum_eq_sum (s := S) (fun a ha ↦ by simp [ha])]
        rw [show (∑ a ∈ S, if ha : a ∈ S then
              (∑' b : V, if b ∉ S then G.b a b else 0) * extendFin F v a ^ 2 else 0) =
            ∑ x : F, if ha : x.1.1 ∈ S then
              (∑' b : V, if b ∉ S then G.b x.1.1 b else 0) * extendFin F v x.1.1 ^ 2 else 0 by
          dsimp [S]
          rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hxS : x.1.1 ∈ S :=
          Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
        rw [dite_eq_left hxS, extendFin_apply_mem]
        congr 1
        have hsum_F : (∑ y : F, G.b x.1.1 y.1.1) = ∑ b ∈ S, G.b x.1.1 b := by
          dsimp [S]
          rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        rw [killWeight_def, deg_def, hsum_F]
        have hdeg_sp : (∑' b : V, G.b x.1.1 b) =
            (∑ b ∈ S, G.b x.1.1 b) +
              ∑' b : V, if b ∉ S then G.b x.1.1 b else 0 := by
          rw [← Summable.sum_add_tsum_compl (s := S) (G.b_summable x.1.1)]
          congr 1
          rw [tsum_subtype (s := (↑S : Set V)ᶜ) (fun b : V ↦ G.b x.1.1 b)]
          refine tsum_congr fun b ↦ ?_
          by_cases hb : b ∈ S <;> simp [hb]
        linarith
      have hhalf2_eq : (∑' p : V × V,
          if p.2 ∈ S ∧ p.1 ∉ S then G.b p.2 p.1 * extendFin F v p.2 ^ 2 else 0) =
          ∑ x : F, G.killWeight F x * v x ^ 2 := by
        have hswap : (∑' p : V × V,
            if p.2 ∈ S ∧ p.1 ∉ S then G.b p.2 p.1 * extendFin F v p.2 ^ 2 else 0) =
            ∑' p : V × V,
              if p.1 ∈ S ∧ p.2 ∉ S then G.b p.1 p.2 * extendFin F v p.1 ^ 2 else 0 :=
          (Equiv.prodComm V V).tsum_eq
            (fun p : V × V ↦
              if p.1 ∈ S ∧ p.2 ∉ S then G.b p.1 p.2 * extendFin F v p.1 ^ 2 else 0)
        rw [hswap]
        exact hhalf_eq
      rw [hhalf_eq, hhalf2_eq]
      ring
    rw [hdiag_sum, hcompl_sum, finEnergy_def]
    ring
  rw [graphEnergy_def]
  simp_rw [hterm_real]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun p ↦ mul_nonneg (G.b_nonneg _ _) (sq_nonneg _)) hs_all,
    htsum_eq, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- Every connected component admits an increasing finite exhaustion containing a given basepoint
`v₀ ∈ C`. -/
theorem exists_exhaustion_of_isConnectedComponent {C : Set V}
    (hC : G.IsConnectedComponent C) (v₀ : C) :
    ∃ F : ℕ → Finset C, v₀ ∈ F 0 ∧ Monotone F ∧ ∀ x : C, ∃ k : ℕ, x ∈ F k := by
  classical
  have : Countable C := G.countable_of_isConnectedComponent hC
  have : Nonempty C := ⟨v₀⟩
  let enum : ℕ → C := Classical.choose (exists_surjective_nat C)
  have henum : Function.Surjective enum := Classical.choose_spec (exists_surjective_nat C)
  let F : ℕ → Finset C := fun k ↦ insert v₀ ((Finset.range (k + 1)).image enum)
  refine ⟨F, Finset.mem_insert_self _ _, fun a b hab ↦ ?_, fun x ↦ ?_⟩
  · intro z hz
    simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz ⊢
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, by omega, rfl⟩
  · obtain ⟨k, rfl⟩ := henum x
    refine ⟨k, ?_⟩
    simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨k, by omega, rfl⟩

end WeightedGraph

end Papers.arxiv_2605_21069
