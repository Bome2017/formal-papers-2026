module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Shariat, Matt Hoogsteder-Riera, Marco
   Tomamichel, "Monotonicity of the Rényi channel capacity under non-signaling assisted channel
   simulation", arXiv:2609.34213 (v1), https://arxiv.org/abs/2609.34213. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RenyiCapacity.Endpoints
public import Papers.arxiv_2609_34213.NonSignaling

/-!
# Monotonicity of Rényi Channel Capacity at Order $\alpha = \infty$

Formalization of Section 3.4 (`sec6alphainf.tex`): the variational linearization of the
column-maximum sum
$\lVert M_W \rVert_1 = \sum_y \max_x W(y \mid x)$, monotonicity of $R_\infty(W)$ under one-way
no-forward signaling simulation (Remark `\label{rem:only-ns2}`), and Lemma 4 for general
non-signaling super-channels.

## Main declarations

- `Papers.arxiv_2609_34213.colMaxSum`: the column-maximum sum
  $\lVert M_W \rVert_1 = \sum_{y \in Y} \max_{x \in X} W(y \mid x)$.
- `Papers.arxiv_2609_34213.renyiCapacity_top_eq_log_colMaxSum`: closed-form identity
  $R_\infty(W) = \log \lVert M_W \rVert_1$.
- `Papers.arxiv_2609_34213.exists_reverseChannel_colMaxSum`,
  `Papers.arxiv_2609_34213.colMaxSum_eq_iSup_reverseChannel`: variational linearization
  $\sum_{y \in Y} \max_{x \in X} W(y \mid x) =
    \max_{\sigma} \sum_{x, y} \sigma(x \mid y)\, W(y \mid x)$.
- `Papers.arxiv_2609_34213.renyiCapacity_top_le_of_forwardNonSignalingSimulable`: monotonicity of
  $R_\infty$ under forward-non-signaling simulation (Remark `\label{rem:only-ns2}`).
- `renyiCapacity_top_le_of_nonSignalingSimulable`: Lemma 4, $R_\infty(W') \le R_\infty(W)$ under
  non-signaling simulation.

## Source correspondence

- `sec6alphainf.tex` (Section 3.4):
  - `\eqref{eq:dinf}`–`\eqref{eq:rinf-closed-form}`: `colMaxSum`, `colMaxSum_def`,
    `renyiCapacity_top_eq_log_colMaxSum`.
  - `\eqref{eq:variational}`: `exists_reverseChannel_colMaxSum`, `colMaxSum_eq_iSup_reverseChannel`.
  - `\eqref{eq:inf-step-1}`–`\eqref{eq:inf-final}` and Remark `\label{rem:only-ns2}`:
    `renyiCapacity_top_le_of_forwardNonSignalingSimulable`.
  - Lemma 4 (`\label{lem:alphainf}`, `\eqref{eq:lemma-alphainf}`):
    `renyiCapacity_top_le_of_nonSignalingSimulable`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2609_34213

/-! ### Column-maximum sum and variational linearization -/

section ColMaxSum

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]
  have h1 : ∑ a : α, p a = 1 := (tsum_fintype (fun a : α ↦ p a)).symm.trans p.tsum_coe
  rw [h1, ENNReal.toReal_one]

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- Column-maximum sum $\lVert M_W \rVert_1 = \sum_{y \in Y} \max_{x \in X} W(y \mid x)$ of a
discrete channel `W : DiscreteChannel X Y` (`\eqref{eq:rinf-closed-form}`). -/
def colMaxSum (W : DiscreteChannel X Y) : ℝ :=
  ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ (W x y).toReal)

/-- Definitional unfolding of `colMaxSum`. -/
lemma colMaxSum_def (W : DiscreteChannel X Y) :
    colMaxSum W = ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ (W x y).toReal) :=
  rfl

/-- Strict positivity of `colMaxSum W` for any channel `W` on nonempty finite alphabets. -/
theorem colMaxSum_pos (W : DiscreteChannel X Y) : 0 < colMaxSum W := by
  let _ : Nonempty Y := (W (Classical.arbitrary X)).support_nonempty.nonempty
  obtain ⟨y₀, hy₀⟩ := (W (Classical.arbitrary X)).support_nonempty
  have hw₀ : 0 < (W (Classical.arbitrary X) y₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ y₀).1 hy₀)
      ((W (Classical.arbitrary X)).apply_ne_top y₀)
  rw [colMaxSum_def]
  exact (hw₀.trans_le (Finset.le_sup' (fun x : X ↦ (W x y₀).toReal)
    (Finset.mem_univ (Classical.arbitrary X)))).trans_le
    (Finset.single_le_sum
      (f := fun y : Y ↦ Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ (W x y).toReal))
      (fun y _ ↦ ENNReal.toReal_nonneg.trans
        (Finset.le_sup' (fun x : X ↦ (W x y).toReal) (Finset.mem_univ (Classical.arbitrary X))))
      (Finset.mem_univ y₀))

/-- Closed-form identity $R_\infty(W) = \log \lVert M_W \rVert_1$
(`\eqref{eq:rinf-closed-form}`). -/
theorem renyiCapacity_top_eq_log_colMaxSum (W : DiscreteChannel X Y) :
    renyiCapacity ⊤ W = Real.log (colMaxSum W) :=
  renyiCapacity_top_eq_log_sum_sup' W

/-- Upper bound $\sum_{x, y} \sigma(x \mid y)\, W(y \mid x) \le \lVert M_W \rVert_1$ for every
reverse channel $\sigma : Y \to \mathrm{PMF}(X)$. -/
theorem sum_reverseChannel_mul_le_colMaxSum (W : DiscreteChannel X Y)
    (σ : DiscreteChannel Y X) :
    (∑ x : X, ∑ y : Y, (σ y x).toReal * (W x y).toReal) ≤ colMaxSum W := by
  rw [Finset.sum_comm, colMaxSum_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  calc ∑ x : X, (σ y x).toReal * (W x y).toReal
      ≤ ∑ x : X, (σ y x).toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun x' : X ↦ (W x' y).toReal) :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun x' : X ↦ (W x' y).toReal) (Finset.mem_univ x))
            ENNReal.toReal_nonneg
    _ = Finset.univ.sup' Finset.univ_nonempty (fun x' : X ↦ (W x' y).toReal) := by
        rw [← Finset.sum_mul, pmf_sum_toReal_eq_one (σ y), one_mul]

/-- Existence of a deterministic reverse channel $\sigma^*$ attaining $\lVert M_W \rVert_1$ in
`\eqref{eq:variational}`. -/
theorem exists_reverseChannel_colMaxSum (W : DiscreteChannel X Y) :
    ∃ σ : DiscreteChannel Y X,
      (∑ x : X, ∑ y : Y, (σ y x).toReal * (W x y).toReal) = colMaxSum W := by
  classical
  have hmax : ∀ y : Y, ∃ x_y : X,
      (W x_y y).toReal = Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ (W x y).toReal) := by
    intro y
    obtain ⟨x_y, _, hx_y⟩ :=
      Finset.exists_max_image Finset.univ (fun x : X ↦ (W x y).toReal) Finset.univ_nonempty
    exact ⟨x_y, le_antisymm
      (Finset.le_sup' (fun x : X ↦ (W x y).toReal) (Finset.mem_univ x_y))
      (Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ hx_y x (Finset.mem_univ x))⟩
  choose xStar hxStar using hmax
  refine ⟨fun y ↦ PMF.pure (xStar y), ?_⟩
  rw [Finset.sum_comm, colMaxSum_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single (xStar y)]
  · simp [PMF.pure_apply, hxStar y]
  · intro x _ hx
    simp [PMF.pure_apply, hx]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (xStar y)))

/-- Variational linearization of the column-maximum sum (`\eqref{eq:variational}`):
$$\sum_{y \in Y} \max_{x \in X} W(y \mid x) =
  \sup_{\sigma} \sum_{x \in X, y \in Y} \sigma(x \mid y)\, W(y \mid x).$$ -/
theorem colMaxSum_eq_iSup_reverseChannel (W : DiscreteChannel X Y) :
    colMaxSum W = ⨆ σ : DiscreteChannel Y X, ∑ x : X, ∑ y : Y, (σ y x).toReal * (W x y).toReal := by
  have hbdd : BddAbove (Set.range fun σ : DiscreteChannel Y X ↦
      ∑ x : X, ∑ y : Y, (σ y x).toReal * (W x y).toReal) :=
    ⟨colMaxSum W, Set.forall_mem_range.2 (sum_reverseChannel_mul_le_colMaxSum W)⟩
  obtain ⟨σStar, hσStar⟩ := exists_reverseChannel_colMaxSum W
  exact le_antisymm (hσStar ▸ le_ciSup hbdd σStar)
    (ciSup_le (sum_reverseChannel_mul_le_colMaxSum W))

end ColMaxSum

/-! ### Monotonicity of $R_\infty$ under forward-non-signaling and non-signaling simulation -/

section MonotonicityTop

/-- **Monotonicity of order-$\infty$ Rényi capacity under forward-non-signaling simulation**
(Remark `\label{rem:only-ns2}`): because the variational linearization `\eqref{eq:variational}`
uses only the no-forward signaling marginal `\eqref{eq:ns2}`, $R_\infty(W') \le R_\infty(W)$ holds
for every channel $W'$ simulable from $W$ by a one-way no-forward signaling box. -/
theorem renyiCapacity_top_le_of_forwardNonSignalingSimulable {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    {W' : DiscreteChannel X' Y'} {W : DiscreteChannel X Y}
    (h : ForwardNonSignalingSimulable W' W) :
    renyiCapacity ⊤ W' ≤ renyiCapacity ⊤ W := by
  rcases isEmpty_or_nonempty X' with hEmpty' | hNonempty'
  · rw [renyiCapacity_eq_zero_of_isEmpty]
    exact renyiCapacity_nonneg ⊤ W
  · obtain ⟨B, hW'⟩ := h
    have hex_x : Nonempty X := by
      obtain ⟨z, _⟩ := (B.box (Classical.arbitrary X', Classical.arbitrary Y)).support_nonempty
      exact ⟨z.1⟩
    obtain ⟨σStar, hσStar⟩ := exists_reverseChannel_colMaxSum W'
    let A : X → Y → ℝ := fun x y ↦
      ∑ x' : X', ∑ y' : Y', (σStar y' x').toReal * (B.box (x', y) (x, y')).toReal
    have hA_nn : ∀ x y, 0 ≤ A x y := fun x y ↦
      Finset.sum_nonneg fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hA_sum : ∀ y : Y, ∑ x : X, A x y = 1 := by
      intro y
      dsimp [A]
      rw [Finset.sum_comm]
      have hswap : ∀ x' : X',
          (∑ x : X, ∑ y' : Y', (σStar y' x').toReal * (B.box (x', y) (x, y')).toReal) =
          ∑ y' : Y', (σStar y' x').toReal * (B.forwardMarginal y y').toReal := fun x' ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [← Finset.mul_sum, B.toReal_sum_fst_box_eq_forwardMarginal]
      simp_rw [hswap]
      rw [Finset.sum_comm]
      have hrow : ∀ y' : Y',
          (∑ x' : X', (σStar y' x').toReal * (B.forwardMarginal y y').toReal) =
          (B.forwardMarginal y y').toReal := fun y' ↦ by
        rw [← Finset.sum_mul, pmf_sum_toReal_eq_one (σStar y'), one_mul]
      simp_rw [hrow]
      exact pmf_sum_toReal_eq_one (B.forwardMarginal y)
    have hW'_toReal : ∀ x' y', (W' x' y').toReal =
        ∑ x : X, ∑ y : Y, (B.box (x', y) (x, y')).toReal * (W x y).toReal := by
      intro x' y'
      rw [hW' x' y', ENNReal.toReal_sum fun x _ ↦
        ENNReal.sum_ne_top.mpr fun y _ ↦
          ENNReal.mul_ne_top ((B.box (x', y)).apply_ne_top (x, y')) ((W x).apply_ne_top y)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ENNReal.toReal_sum fun y _ ↦
        ENNReal.mul_ne_top ((B.box (x', y)).apply_ne_top (x, y')) ((W x).apply_ne_top y)]
      exact Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul
    have hcol_le : colMaxSum W' ≤ colMaxSum W := by
      calc colMaxSum W'
          = ∑ x' : X', ∑ y' : Y', (σStar y' x').toReal * (W' x' y').toReal := hσStar.symm
        _ = ∑ x' : X', ∑ y' : Y', (σStar y' x').toReal *
              ∑ x : X, ∑ y : Y, (B.box (x', y) (x, y')).toReal * (W x y).toReal := by
            simp_rw [hW'_toReal]
        _ = ∑ y : Y, ∑ x : X, A x y * (W x y).toReal := by
            dsimp [A]
            have h1' : ∀ x' : X',
                (∑ y' : Y', (σStar y' x').toReal *
                  ∑ x : X, ∑ y : Y, (B.box (x', y) (x, y')).toReal * (W x y).toReal) =
                ∑ x : X, ∑ y : Y, ∑ y' : Y',
                  ((σStar y' x').toReal * (B.box (x', y) (x, y')).toReal) * (W x y).toReal := by
              intro x'
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm (f := fun (y' : Y') (x : X) ↦
                ∑ y : Y, (σStar y' x').toReal * ((B.box (x', y) (x, y')).toReal * (W x y).toReal))]
              refine Finset.sum_congr (M := ℝ) rfl fun x _ ↦ ?_
              rw [Finset.sum_comm (f := fun (y' : Y') (y : Y) ↦
                (σStar y' x').toReal * ((B.box (x', y) (x, y')).toReal * (W x y).toReal))]
              refine Finset.sum_congr (M := ℝ) rfl fun y _ ↦
                Finset.sum_congr rfl fun y' _ ↦ by ring
            simp_rw [h1']
            have hswap_outer :
                (∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
                  ((σStar y' x').toReal * (B.box (x', y) (x, y')).toReal) * (W x y).toReal) =
                ∑ y : Y, ∑ x : X, ∑ x' : X', ∑ y' : Y',
                  ((σStar y' x').toReal * (B.box (x', y) (x, y')).toReal) * (W x y).toReal := by
              calc (∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
                    ((σStar y' x').toReal * (B.box (x', y) (x, y')).toReal) * (W x y).toReal)
                  = ∑ x : X, ∑ x' : X', ∑ y : Y, ∑ y' : Y',
                      ((σStar y' x').toReal * (B.box (x', y) (x, y')).toReal) * (W x y).toReal :=
                      Finset.sum_comm
                _ = ∑ x : X, ∑ y : Y, ∑ x' : X', ∑ y' : Y',
                      ((σStar y' x').toReal * (B.box (x', y) (x, y')).toReal) * (W x y).toReal :=
                      Finset.sum_congr (M := ℝ) rfl fun x _ ↦ Finset.sum_comm
                _ = ∑ y : Y, ∑ x : X, ∑ x' : X', ∑ y' : Y',
                      ((σStar y' x').toReal * (B.box (x', y) (x, y')).toReal) * (W x y).toReal :=
                      Finset.sum_comm
            rw [hswap_outer]
            refine Finset.sum_congr (M := ℝ) rfl fun y _ ↦
              Finset.sum_congr (M := ℝ) rfl fun x _ ↦ ?_
            simp_rw [← Finset.sum_mul]
        _ ≤ colMaxSum W := by
            rw [colMaxSum_def]
            refine Finset.sum_le_sum fun y _ ↦ ?_
            calc ∑ x : X, A x y * (W x y).toReal
                ≤ ∑ x : X, A x y *
                    Finset.univ.sup' Finset.univ_nonempty (fun x' : X ↦ (W x' y).toReal) :=
                  Finset.sum_le_sum fun x _ ↦
                    mul_le_mul_of_nonneg_left
                      (Finset.le_sup' (fun x' : X ↦ (W x' y).toReal) (Finset.mem_univ x))
                      (hA_nn x y)
              _ = Finset.univ.sup' Finset.univ_nonempty (fun x' : X ↦ (W x' y).toReal) := by
                  rw [← Finset.sum_mul, hA_sum y, one_mul]
    rw [renyiCapacity_top_eq_log_colMaxSum, renyiCapacity_top_eq_log_colMaxSum]
    exact Real.log_le_log (colMaxSum_pos W') hcol_le

/-- **Monotonicity of order-$\infty$ Rényi channel capacity** (Lemma 4):
if `W'` is non-signaling simulable from `W`, then $R_\infty(W') \le R_\infty(W)$. -/
theorem renyiCapacity_top_le_of_nonSignalingSimulable {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    {W' : DiscreteChannel X' Y'} {W : DiscreteChannel X Y}
    (h : NonSignalingSimulable W' W) :
    renyiCapacity ⊤ W' ≤ renyiCapacity ⊤ W :=
  renyiCapacity_top_le_of_forwardNonSignalingSimulable h.forwardNonSignalingSimulable

end MonotonicityTop

end Papers.arxiv_2609_34213

end
