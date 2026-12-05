module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Muñiz Subiñas, Alejandro Mata Ali,
   Jorge Martínez Martín, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Quantum-inspired Tensor Network for QUBO, QUDO and Tensor QUDO Problems with k-neighbors",
   arXiv:2603.28065, https://arxiv.org/abs/2603.28065. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2603_28065.Defs
public import Papers.arxiv_2603_28065.TensorNetwork
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Transfer-Matrix Chain Representation and Intermediate Reuse for $k$-Neighbors QUDO / T-QUDO

Formalizes the matrix-vector multiplication representation of the $k$-neighbors tensor
network (Sec. 3.2.1–3.2.2, Fig. 5, Sec. 3.3, Sec. 5.1 `main.tex:558`) and reuse of
intermediate contracted vectors (Sec. 3.2.2 `main.tex:341`, Sec. 4 `main.tex:380`).

## Main definitions

* `WindowState`: bond state space `(Fin k → Fin d)` of dimension `d^k` (`main.tex:341`).
* `shiftWindow`, `rowStepWeight`, `transferMatrix`: explicit `d^k × d^k` shift-structured
  transfer matrices `N^l` (`main.tex:337-349`).
* `suffixVec`: bottom-to-top matrix-vector contraction chain `B_l = N^l *ᵥ B_{l+1}`.
* `reuseScore`: local single-step evaluation reusing stored intermediate vector `B_{m+1}`.

## Main results

* `card_support_transferMatrix`: each `d^k × d^k` transfer matrix has exactly `d^{k+1}`
  nonzero entries (`main.tex:349`).
* `transferMatrix_mulVec`: exact sparse matrix-vector multiplication formula.
* `suffixVec_eq_sum_exp`: bottom-to-top matrix-vector chain equals the exact suffix
  partition function.
* `matrixMethod_firstMarginal_eq_marginalWeight` and `matrixMethod_eq_staircaseTN`: exact
  equality of the matrix-vector method and the staircase tensor network method
  (`main.tex:337-349, 558`).
* `condMarginalWeight_eq_prefix_mul_reuseScore` and
  `condMarginalWeight_le_iff_reuseScore_le`: exactness of intermediate vector reuse for
  sequential determination of every variable `m` (`main.tex:341, 380`).
-/

public section

namespace Papers.arxiv_2603_28065

open scoped BigOperators
open Cslib.Circuits.Frontier

/-! ### Bond Window State, Shift Operator, and Transfer Matrix -/

/-- A $k$-variable bond window state `(x_{l-k}, ..., x_{l-1}) ∈ {0, ..., d - 1}^k` of
cardinality `d^k` (`main.tex:341`). -/
abbrev WindowState (k d : ℕ) : Type := Fin k → Fin d

/-- Shift a window `(a_0, a_1, ..., a_{k-1})` left by one position and append `z`:
`(a_1, ..., a_{k-1}, z)`. -/
def shiftWindow {k d : ℕ} (u : WindowState k d) (z : Fin d) : WindowState k d :=
  fun r ↦ if hr : (r : ℕ) + 1 < k then u ⟨(r : ℕ) + 1, hr⟩ else z

/-- The last coordinate of `shiftWindow u z` is `z`. -/
theorem shiftWindow_last {k d : ℕ} (hk : 1 ≤ k) (u : WindowState k d) (z : Fin d) :
    shiftWindow u z ⟨k - 1, by omega⟩ = z := by
  have hnot : ¬((k - 1) + 1 < k) := by omega
  simp [shiftWindow, hnot]

/-- The earlier coordinates of `shiftWindow u z` shift `u` by one slot. -/
theorem shiftWindow_of_lt {k d : ℕ} (u : WindowState k d) (z : Fin d)
    {r : Fin k} (hr : (r : ℕ) + 1 < k) :
    shiftWindow u z r = u ⟨(r : ℕ) + 1, hr⟩ := by
  simp [shiftWindow, hr]

/-- Local row-`l` Boltzmann weight combining diagonal `ϕ_{ll}(z)` with the active
backward $k$-neighbor couplings `ϕ_{l + s - k, l}(u_s, z)`. -/
noncomputable def rowStepWeight {n d k : ℕ}
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    (l : Fin n) (u : WindowState k d) (z : Fin d) : ℝ :=
  phiDiagTqudo Qhat τ l z *
    ∏ s : Fin k,
      if hs : k ≤ (l : ℕ) + (s : ℕ) then
        phiCrossTqudo Qhat τ ⟨(l : ℕ) + (s : ℕ) - k, by omega⟩ l (u s) z
      else 1

/-- Evaluation of `rowStepWeight`. -/
theorem rowStepWeight_eq {n d k : ℕ}
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    (l : Fin n) (u : WindowState k d) (z : Fin d) :
    rowStepWeight Qhat τ l u z =
      phiDiagTqudo Qhat τ l z *
        ∏ s : Fin k,
          if hs : k ≤ (l : ℕ) + (s : ℕ) then
            phiCrossTqudo Qhat τ ⟨(l : ℕ) + (s : ℕ) - k, by omega⟩ l (u s) z
          else 1 := by
  rfl

/-- Positivity of `rowStepWeight`. -/
theorem rowStepWeight_pos {n d k : ℕ}
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    (l : Fin n) (u : WindowState k d) (z : Fin d) :
    0 < rowStepWeight Qhat τ l u z := by
  unfold rowStepWeight
  refine mul_pos (phiDiagTqudo_pos Qhat τ l z) (Finset.prod_pos fun s _ ↦ ?_)
  split_ifs
  · exact phiCrossTqudo_pos Qhat τ _ l (u s) z
  · norm_num

/-- `d^k × d^k` transfer matrix `N^l` for row `l` of the $k$-neighbors tensor network
(`main.tex:337-349`, Fig. 5). -/
noncomputable def transferMatrix {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (l : Fin n) :
    Matrix (WindowState k d) (WindowState k d) ℝ :=
  Matrix.of fun u v ↦
    if v = shiftWindow u (v ⟨k - 1, by omega⟩) then
      rowStepWeight Qhat τ l u (v ⟨k - 1, by omega⟩)
    else 0

/-- Exact sparsity of `transferMatrix` (`main.tex:349`): because `k - 1` pairs of
input-output indices match, each `d^k × d^k` transfer matrix has exactly `d^{k+1}`
nonzero entries. -/
theorem card_support_transferMatrix {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (l : Fin n) :
    (Finset.univ.filter (fun p : WindowState k d × WindowState k d ↦
      transferMatrix hk Qhat τ l p.1 p.2 ≠ 0)).card = d ^ (k + 1) := by
  have hfilt :
      Finset.univ.filter (fun p : WindowState k d × WindowState k d ↦
        transferMatrix hk Qhat τ l p.1 p.2 ≠ 0) =
      Finset.univ.image (fun q : WindowState k d × Fin d ↦ (q.1, shiftWindow q.1 q.2)) := by
    ext ⟨u, v⟩
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Prod.mk.injEq, transferMatrix, Matrix.of_apply]
    split_ifs with h
    · simp only [ne_eq, ne_of_gt (rowStepWeight_pos Qhat τ l u _),
        not_false_eq_true, true_iff]
      exact ⟨(u, v ⟨k - 1, by omega⟩), rfl, h.symm⟩
    · simp only [ne_eq, not_true_eq_false, false_iff, not_exists]
      intro ⟨u', z⟩ ⟨hu, hv⟩
      subst hu
      have hz : v ⟨k - 1, by omega⟩ = z := by
        rw [← hv, shiftWindow_last hk]
      exact h (hv.symm.trans (by rw [hz]))
  rw [hfilt, Finset.card_image_of_injective]
  · simp [pow_succ]
  · intro ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ hEq
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, hshift⟩
    have hz : z₁ = z₂ := by
      have hlast := congrFun hshift ⟨k - 1, by omega⟩
      simpa [shiftWindow_last hk] using hlast
    exact Prod.ext rfl hz

/-- Exact sparse matrix-vector multiplication formula for `transferMatrix`:
`(N^l *ᵥ vec) u = ∑ z, rowStepWeight l u z * vec (shiftWindow u z)`. -/
theorem transferMatrix_mulVec {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (l : Fin n)
    (vec : WindowState k d → ℝ) (u : WindowState k d) :
    ((transferMatrix hk Qhat τ l).mulVec vec) u =
      ∑ z : Fin d, rowStepWeight Qhat τ l u z * vec (shiftWindow u z) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have hsub :
      ∑ v : WindowState k d, transferMatrix hk Qhat τ l u v * vec v =
      ∑ v ∈ Finset.univ.image (shiftWindow u),
        transferMatrix hk Qhat τ l u v * vec v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvNot ↦ ?_
    have hne : v ≠ shiftWindow u (v ⟨k - 1, by omega⟩) := by
      intro hEq
      exact hvNot (Finset.mem_image.mpr ⟨v ⟨k - 1, by omega⟩, Finset.mem_univ _, hEq.symm⟩)
    simp [transferMatrix, hne]
  have hinj : Function.Injective (shiftWindow u) := by
    intro z₁ z₂ hEq
    have hlast := congrFun hEq ⟨k - 1, by omega⟩
    simpa [shiftWindow_last hk] using hlast
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp [transferMatrix, shiftWindow_last hk]

/-! ### Bottom-to-Top Matrix-Vector Contraction Chain (`suffixVec`) -/

private noncomputable def suffixVecAux {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) :
    (rem : ℕ) → rem ≤ n → WindowState k d → ℝ
  | 0, _ => fun _ ↦ 1
  | rem + 1, h =>
    (transferMatrix hk Qhat τ ⟨n - (rem + 1), by omega⟩).mulVec
      (suffixVecAux hk Qhat τ rem (by omega))

/-- Bottom-to-top intermediate contracted vector `B_l` obtained by multiplying `n - l`
transfer matrices `N^l *ᵥ ... *ᵥ N^{n-1} *ᵥ 1` (`main.tex:341, 380`). -/
noncomputable def suffixVec {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    (l : ℕ) : WindowState k d → ℝ :=
  suffixVecAux hk Qhat τ (n - l) (Nat.sub_le n l)

/-- Boundary condition `B_n = 1`. -/
theorem suffixVec_end {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (u : WindowState k d) :
    suffixVec hk Qhat τ n u = 1 := by
  simp [suffixVec, suffixVecAux]

/-- Matrix-vector recurrence `B_l = N^l *ᵥ B_{l+1}` for `l < n`. -/
theorem suffixVec_step {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    {l : ℕ} (hl : l < n) :
    suffixVec hk Qhat τ l =
      (transferMatrix hk Qhat τ ⟨l, hl⟩).mulVec (suffixVec hk Qhat τ (l + 1)) := by
  unfold suffixVec
  have hsub : n - l = (n - (l + 1)) + 1 := by omega
  have hEq : ∀ (r : ℕ) (hr : r ≤ n) (hEqr : r = (n - (l + 1)) + 1),
      suffixVecAux hk Qhat τ r hr =
        (transferMatrix hk Qhat τ ⟨l, hl⟩).mulVec
          (suffixVecAux hk Qhat τ (n - (l + 1)) (Nat.sub_le n (l + 1))) := by
    intro r hr hEqr
    subst hEqr
    dsimp only [suffixVecAux]
    have hidx : (⟨n - (n - (l + 1) + 1), by omega⟩ : Fin n) = ⟨l, hl⟩ := by
      apply Fin.ext; change n - (n - (l + 1) + 1) = l; omega
    rw [hidx]
  exact hEq (n - l) (Nat.sub_le n l) hsub

/-- Positivity of every intermediate contracted vector `B_l` when `d > 0`. -/
theorem suffixVec_pos {n d k : ℕ} [NeZero d] (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    (l : ℕ) (u : WindowState k d) :
    0 < suffixVec hk Qhat τ l u := by
  have haux : ∀ (rem : ℕ) (hrem : rem ≤ n) (u : WindowState k d),
      0 < suffixVecAux hk Qhat τ rem hrem u := by
    intro rem
    induction rem with
    | zero => intro _ _; simp [suffixVecAux]
    | succ rem ih =>
      intro hrem u
      dsimp only [suffixVecAux]
      rw [transferMatrix_mulVec]
      refine Finset.sum_pos (fun z _ ↦ mul_pos (rowStepWeight_pos ..) (ih _ _)) ?_
      exact ⟨0, Finset.mem_univ _⟩
  exact haux (n - l) (Nat.sub_le n l) u

/-- Local reuse score at variable `m`, combining `rowStepWeight` with the stored
intermediate vector `B_{m+1}` (`main.tex:341, 380, 444-454`). -/
noncomputable def reuseScore {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    {m : ℕ} (hm : m < n) (u : WindowState k d) (z : Fin d) : ℝ :=
  rowStepWeight Qhat τ ⟨m, hm⟩ u z *
    suffixVec hk Qhat τ (m + 1) (shiftWindow u z)

/-- Evaluation of `reuseScore`. -/
theorem reuseScore_eq {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    {m : ℕ} (hm : m < n) (u : WindowState k d) (z : Fin d) :
    reuseScore hk Qhat τ hm u z =
      rowStepWeight Qhat τ ⟨m, hm⟩ u z *
        suffixVec hk Qhat τ (m + 1) (shiftWindow u z) := by
  rfl

/-- Positivity of `reuseScore` when `d > 0`. -/
theorem reuseScore_pos {n d k : ℕ} [NeZero d] (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    {m : ℕ} (hm : m < n) (u : WindowState k d) (z : Fin d) :
    0 < reuseScore hk Qhat τ hm u z :=
  mul_pos (rowStepWeight_pos ..) (suffixVec_pos hk Qhat τ (m + 1) _)

/-! ### Prefix-Suffix Cost Splitting and Exact Contraction Equivalence -/

/-- Concatenate a prefix `pref : Fin m → Fin d` and a suffix `suf : Fin (n - m) → Fin d`
into a full configuration `Config n d`. -/
def joinConfig {n d m : ℕ} (hm : m ≤ n) (pref : Fin m → Fin d) (suf : Fin (n - m) → Fin d) :
    Config n d :=
  fun i ↦ if hi : (i : ℕ) < m then pref ⟨(i : ℕ), hi⟩ else suf ⟨(i : ℕ) - m, by omega⟩

/-- Evaluation of `joinConfig` on prefix indices `i < m`. -/
theorem joinConfig_of_lt {n d m : ℕ} (hm : m ≤ n) (pref : Fin m → Fin d)
    (suf : Fin (n - m) → Fin d) {i : Fin n} (hi : (i : ℕ) < m) :
    joinConfig hm pref suf i = pref ⟨(i : ℕ), hi⟩ := by
  simp [joinConfig, hi]

/-- Evaluation of `joinConfig` on suffix indices `m ≤ i`. -/
theorem joinConfig_of_ge {n d m : ℕ} (hm : m ≤ n) (pref : Fin m → Fin d)
    (suf : Fin (n - m) → Fin d) {i : Fin n} (hi : m ≤ (i : ℕ)) :
    joinConfig hm pref suf i = suf ⟨(i : ℕ) - m, by omega⟩ := by
  have hnot : ¬((i : ℕ) < m) := not_lt.mpr hi
  simp [joinConfig, hnot]

/-- Prefix contribution to `kNeighborTqudoCost`: terms `(i, j)` with `i ≤ j < m` and
`j ≤ i + k`. -/
def prefixCost {n d : ℕ} (k : ℕ) (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    {m : ℕ} (hm : m ≤ n) (pref : Fin m → Fin d) : ℝ :=
  ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k),
    Qhat ⟨(i : ℕ), lt_of_lt_of_le i.isLt hm⟩ ⟨(j : ℕ), lt_of_lt_of_le j.isLt hm⟩ (pref i) (pref j)

/-- Suffix contribution to `kNeighborTqudoCost`: all terms `(i, j)` with `m ≤ j`, `i ≤ j`,
and `j ≤ i + k`, evaluated on `joinConfig hm pref suf`. -/
def suffixCost {n d : ℕ} (k : ℕ) (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    {m : ℕ} (hm : m ≤ n) (pref : Fin m → Fin d) (suf : Fin (n - m) → Fin d) : ℝ :=
  let x := joinConfig hm pref suf
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m ≤ (j : ℕ)),
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k),
      Qhat i j (x i) (x j)

/-- Window-prefix alignment predicate: `u` holds the last `min m k` entries of `pref`. -/
def WindowMatches {d k m : ℕ} (pref : Fin m → Fin d) (u : WindowState k d) : Prop :=
  ∀ s : Fin k, (hs : k ≤ m + (s : ℕ)) → u s = pref ⟨m + (s : ℕ) - k, by omega⟩

/-- Characterization of `WindowMatches`. -/
theorem windowMatches_iff {d k m : ℕ} {pref : Fin m → Fin d} {u : WindowState k d} :
    WindowMatches pref u ↔
      ∀ s : Fin k, (hs : k ≤ m + (s : ℕ)) → u s = pref ⟨m + (s : ℕ) - k, by omega⟩ := by rfl

/-- Canonical window extracted from a prefix `pref : Fin m → Fin d` (padding earlier
inactive slots with `0` when `m < k`). -/
def prefixWindow {d k m : ℕ} [NeZero d] (pref : Fin m → Fin d) : WindowState k d :=
  fun s ↦ if hs : k ≤ m + (s : ℕ) then pref ⟨m + (s : ℕ) - k, by omega⟩ else 0

/-- `prefixWindow pref` satisfies `WindowMatches pref`. -/
theorem windowMatches_prefixWindow {d k m : ℕ} [NeZero d] (pref : Fin m → Fin d) :
    WindowMatches pref (prefixWindow (k := k) pref) := by
  intro s hs
  simp [prefixWindow, hs]

/-- Evaluation of `prefixWindow` on active slots `k ≤ m + s`. -/
theorem prefixWindow_apply_of_le {d k m : ℕ} [NeZero d] (pref : Fin m → Fin d)
    {s : Fin k} (hs : k ≤ m + (s : ℕ)) :
    prefixWindow (k := k) pref s = pref ⟨m + (s : ℕ) - k, by omega⟩ :=
  windowMatches_prefixWindow pref s hs

private def snocPref {d m : ℕ} (pref : Fin m → Fin d) (z : Fin d) : Fin (m + 1) → Fin d :=
  fun i ↦ if hi : (i : ℕ) < m then pref ⟨(i : ℕ), hi⟩ else z

private def consSuf {n d m : ℕ} (hm : m < n) (z : Fin d) (suf : Fin (n - (m + 1)) → Fin d) :
    Fin (n - m) → Fin d :=
  fun r ↦ if hr : (r : ℕ) = 0 then z else suf ⟨(r : ℕ) - 1, by omega⟩

private theorem windowMatches_snocPref {d k m : ℕ} {pref : Fin m → Fin d} {u : WindowState k d}
    (hu : WindowMatches pref u) (z : Fin d) :
    WindowMatches (snocPref pref z) (shiftWindow u z) := by
  intro s hs
  by_cases hlt : (s : ℕ) + 1 < k
  · rw [shiftWindow_of_lt u z hlt]
    have hs' : k ≤ m + ((s : ℕ) + 1) := by omega
    rw [hu ⟨(s : ℕ) + 1, hlt⟩ hs']
    have hltm : m + 1 + (s : ℕ) - k < m := by omega
    simp only [snocPref, hltm, ↓reduceDIte]
    congr 1; apply Fin.ext; change m + ((s : ℕ) + 1) - k = m + 1 + (s : ℕ) - k; omega
  · have hnot : ¬((s : ℕ) + 1 < k) := hlt
    have hsEq : (s : ℕ) + 1 = k := by omega
    have hge : ¬(m + 1 + (s : ℕ) - k < m) := by omega
    simp [shiftWindow, hnot, snocPref, hge]

private theorem joinConfig_consSuf {n d m : ℕ} (hm : m < n) (pref : Fin m → Fin d)
    (z : Fin d) (suf : Fin (n - (m + 1)) → Fin d) :
    joinConfig (le_of_lt hm) pref (consSuf hm z suf) =
      joinConfig hm (snocPref pref z) suf := by
  funext i
  unfold joinConfig consSuf snocPref
  by_cases hi : (i : ℕ) < m
  · have hi1 : (i : ℕ) < m + 1 := by omega
    simp [hi, hi1]
  · by_cases him : (i : ℕ) = m
    · have hi1 : (i : ℕ) < m + 1 := by omega
      have hsub : (i : ℕ) - m = 0 := by omega
      simp [hi, hi1, hsub]
    · have hi1 : ¬((i : ℕ) < m + 1) := by omega
      have hsub : ¬((i : ℕ) - m = 0) := by omega
      simp only [hi, hi1, hsub, ↓reduceDIte]
      congr 1

/-- Cost decomposition `kNeighborTqudoCost = prefixCost + suffixCost` on `joinConfig`. -/
theorem kNeighborTqudoCost_joinConfig {n d m : ℕ} (k : ℕ)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (hm : m ≤ n)
    (pref : Fin m → Fin d) (suf : Fin (n - m) → Fin d) :
    kNeighborTqudoCost k Qhat (joinConfig hm pref suf) =
      prefixCost k Qhat hm pref + suffixCost k Qhat hm pref suf := by
  rw [kNeighborTqudoCost_eq_sum]
  let x := joinConfig hm pref suf
  have hswap :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k),
        Qhat i j (x i) (x j) =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k),
        Qhat i j (x i) (x j) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ (j : ℕ) < m)]
  have hge : Finset.univ.filter (fun j : Fin n ↦ ¬((j : ℕ) < m)) =
      Finset.univ.filter (fun j : Fin n ↦ m ≤ (j : ℕ)) := by
    ext j; simp
  rw [hge]
  congr 1
  unfold prefixCost
  have hswapP :
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k),
        Qhat ⟨(i : ℕ), lt_of_lt_of_le i.isLt hm⟩ ⟨(j : ℕ), lt_of_lt_of_le j.isLt hm⟩
          (pref i) (pref j) =
      ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k),
        Qhat ⟨(i : ℕ), lt_of_lt_of_le i.isLt hm⟩ ⟨(j : ℕ), lt_of_lt_of_le j.isLt hm⟩
          (pref i) (pref j) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswapP]
  refine Finset.sum_bij (fun j hj ↦ ⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ hEq
    have hv := congrArg Fin.val hEq
    exact Fin.ext hv
  · intro j _
    refine ⟨⟨(j : ℕ), lt_of_lt_of_le j.isLt hm⟩, by simp [j.isLt], by simp⟩
  · intro j hj
    have hjm : (j : ℕ) < m := (Finset.mem_filter.mp hj).2
    refine Finset.sum_bij
      (fun i hi ↦ ⟨(i : ℕ), lt_of_le_of_lt (Finset.mem_filter.mp hi).2.1 hjm⟩)
      ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, hi.2⟩
    · intro i₁ _ i₂ _ hEq
      have hv := congrArg Fin.val hEq
      exact Fin.ext hv
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨(i : ℕ), lt_of_lt_of_le i.isLt hm⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi.1, hi.2⟩
    · intro i hi
      have him : (i : ℕ) < m := lt_of_le_of_lt (Finset.mem_filter.mp hi).2.1 hjm
      simp only [x, joinConfig, him, hjm, ↓reduceDIte]

private theorem exp_row_mul_exp_suffix {n d k m : ℕ} (hm : m < n)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    (pref : Fin m → Fin d) (u : WindowState k d) (hu : WindowMatches pref u)
    (z : Fin d) (suf : Fin (n - (m + 1)) → Fin d) :
    rowStepWeight Qhat τ ⟨m, hm⟩ u z *
        Real.exp (-τ * suffixCost k Qhat hm (snocPref pref z) suf) =
      Real.exp (-τ * suffixCost k Qhat (le_of_lt hm) pref (consSuf hm z suf)) := by
  have hrowExp :
      rowStepWeight Qhat τ ⟨m, hm⟩ u z =
        Real.exp (-τ *
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
              i ≤ ⟨m, hm⟩ ∧ m ≤ (i : ℕ) + k),
            Qhat i ⟨m, hm⟩ (joinConfig hm (snocPref pref z) suf i) z) := by
    rw [rowStepWeight_eq, phiDiagTqudo_eq]
    have hprod :
        ∏ s : Fin k,
            (if hs : k ≤ m + (s : ℕ) then
              phiCrossTqudo Qhat τ ⟨m + (s : ℕ) - k, by omega⟩ ⟨m, hm⟩ (u s) z
             else 1) =
        ∏ s ∈ Finset.univ.filter (fun s : Fin k ↦ k ≤ m + (s : ℕ)),
            Real.exp (-τ * Qhat ⟨m + (s : ℕ) - k, by omega⟩ ⟨m, hm⟩ (u s) z) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : Fin k ↦ k ≤ m + (s : ℕ))]
      have h1 :
          ∏ s ∈ Finset.univ.filter (fun s : Fin k ↦ ¬(k ≤ m + (s : ℕ))),
            (if hs : k ≤ m + (s : ℕ) then
              phiCrossTqudo Qhat τ ⟨m + (s : ℕ) - k, by omega⟩ ⟨m, hm⟩ (u s) z
             else 1) = 1 :=
        Finset.prod_eq_one fun s hs ↦ by
          have hnot : ¬(k ≤ m + (s : ℕ)) := (Finset.mem_filter.mp hs).2
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
      rw [h1, mul_one]
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hle : k ≤ m + (s : ℕ) := (Finset.mem_filter.mp hs).2
      rw [dite_eq_left_of_eq_true (eq_true hle), phiCrossTqudo_eq]
    rw [hprod, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    have hdisj :
        (⟨m, hm⟩ : Fin n) ∉
          Finset.univ.filter (fun i : Fin n ↦ i < ⟨m, hm⟩ ∧ m ≤ (i : ℕ) + k) := by
      simp
    have hins :
        insert (⟨m, hm⟩ : Fin n)
          (Finset.univ.filter (fun i : Fin n ↦ i < ⟨m, hm⟩ ∧ m ≤ (i : ℕ) + k)) =
        Finset.univ.filter (fun i : Fin n ↦ i ≤ ⟨m, hm⟩ ∧ m ≤ (i : ℕ) + k) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨hlt, hle⟩)
        · exact ⟨le_rfl, Nat.le_add_right m k⟩
        · exact ⟨le_of_lt hlt, hle⟩
      · rintro ⟨hle, hk'⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, hk'⟩
    rw [← hins, Finset.sum_insert hdisj, mul_add, Finset.mul_sum]
    have hdiagVal : joinConfig hm (snocPref pref z) suf ⟨m, hm⟩ = z := by
      simp [joinConfig, snocPref]
    rw [hdiagVal]
    congr 1
    refine Finset.sum_bij (fun s hs ↦ ⟨m + (s : ℕ) - k, by omega⟩) ?_ ?_ ?_ ?_
    · intro s hs
      have hle : k ≤ m + (s : ℕ) := (Finset.mem_filter.mp hs).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · change m + (s : ℕ) - k < m; omega
      · omega
    · intro s₁ hs₁ s₂ hs₂ hEq
      have h1 : k ≤ m + (s₁ : ℕ) := (Finset.mem_filter.mp hs₁).2
      have h2 : k ≤ m + (s₂ : ℕ) := (Finset.mem_filter.mp hs₂).2
      have hv := congrArg Fin.val hEq
      change m + (s₁ : ℕ) - k = m + (s₂ : ℕ) - k at hv
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hilt : (i : ℕ) < m := hi.1
      have hile : m ≤ (i : ℕ) + k := hi.2
      refine ⟨⟨(i : ℕ) + k - m, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Fin.ext; change m + ((i : ℕ) + k - m) - k = (i : ℕ); omega
    · intro s hs
      have hle : k ≤ m + (s : ℕ) := (Finset.mem_filter.mp hs).2
      have hltm : m + (s : ℕ) - k < m := by omega
      have hltm1 : m + (s : ℕ) - k < m + 1 := by omega
      rw [hu s hle]
      simp only [joinConfig, snocPref, hltm1, hltm, ↓reduceDIte]
  rw [hrowExp, ← Real.exp_add]
  congr 1
  rw [← mul_add]
  congr 1
  unfold suffixCost
  rw [joinConfig_consSuf]
  have hdisj :
      (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ (j : ℕ)) := by
    simp
  have hins :
      insert (⟨m, hm⟩ : Fin n) (Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ (j : ℕ))) =
        Finset.univ.filter (fun j : Fin n ↦ m ≤ (j : ℕ)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [← hins, Finset.sum_insert hdisj]
  have hzm : joinConfig hm (snocPref pref z) suf ⟨m, hm⟩ = z := by
    simp [joinConfig, snocPref]
  simp only [hzm]

/-- Exact suffix partition function theorem (`main.tex:337-349`):
for every `l ≤ n`, prefix `pref : Fin l → Fin d`, and aligned bond window `u`, the
bottom-to-top matrix-vector product `suffixVec hk Qhat τ l hl u` equals the exact sum
of Boltzmann suffix weights over all suffix assignments `suf : Fin (n - l) → Fin d`. -/
theorem suffixVec_eq_sum_exp {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    (l : ℕ) (hl : l ≤ n) (pref : Fin l → Fin d) (u : WindowState k d)
    (hu : WindowMatches pref u) :
    suffixVec hk Qhat τ l u =
      ∑ suf : Fin (n - l) → Fin d, Real.exp (-τ * suffixCost k Qhat hl pref suf) := by
  have hind : ∀ (rem : ℕ) (l : ℕ) (hrem : n - l = rem) (hl : l ≤ n)
      (pref : Fin l → Fin d) (u : WindowState k d), WindowMatches pref u →
      suffixVec hk Qhat τ l u =
        ∑ suf : Fin (n - l) → Fin d, Real.exp (-τ * suffixCost k Qhat hl pref suf) := by
    intro rem
    induction rem with
    | zero =>
      intro l hrem hl pref u _
      have hln : l = n := by omega
      subst l
      rw [suffixVec_end]
      have hcost0 : ∀ suf : Fin (n - n) → Fin d, suffixCost k Qhat le_rfl pref suf = 0 := by
        intro suf
        unfold suffixCost
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hge : n ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
        omega
      simp_rw [hcost0, mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.sub_self,
        pow_zero, nsmul_eq_mul, Nat.cast_one, mul_one]
    | succ rem ih =>
      intro l hrem hl pref u hu
      have hlt : l < n := by omega
      rw [suffixVec_step hk Qhat τ hlt, transferMatrix_mulVec]
      have hstep : ∀ z : Fin d,
          rowStepWeight Qhat τ ⟨l, hlt⟩ u z *
              suffixVec hk Qhat τ (l + 1) (shiftWindow u z) =
          ∑ suf : Fin (n - (l + 1)) → Fin d,
            Real.exp (-τ * suffixCost k Qhat hl pref (consSuf hlt z suf)) := by
        intro z
        rw [ih (l + 1) (by omega) hlt (snocPref pref z) (shiftWindow u z)
          (windowMatches_snocPref hu z), Finset.mul_sum]
        refine Finset.sum_congr rfl fun suf _ ↦ ?_
        exact exp_row_mul_exp_suffix hlt Qhat τ pref u hu z suf
      simp_rw [hstep]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun p _ ↦ consSuf hlt p.1 p.2)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
      · intro ⟨z₁, s₁⟩ _ ⟨z₂, s₂⟩ _ hEq
        have hz : z₁ = z₂ := by
          have h0 := congrFun hEq ⟨0, by omega⟩
          simpa [consSuf] using h0
        have hs : s₁ = s₂ := by
          funext r
          have hr := congrFun hEq ⟨r.val + 1, by omega⟩
          simpa [consSuf] using hr
        exact Prod.ext hz hs
      · intro suf _
        refine ⟨(suf ⟨0, by omega⟩, fun r ↦ suf ⟨r.val + 1, by omega⟩), Finset.mem_univ _, ?_⟩
        funext r
        unfold consSuf
        by_cases hr0 : (r : ℕ) = 0
        · simp only [hr0, ↓reduceDIte]; congr 1; exact Fin.ext hr0.symm
        · simp only [hr0, ↓reduceDIte]; congr 1; apply Fin.ext; change (r : ℕ) - 1 + 1 = (r : ℕ)
          omega
  exact hind (n - l) l rfl hl pref u hu

/-- Exact conditioned marginal formula using stored intermediate vector `B_{m+1}`
(`main.tex:341, 380`):
`condMarginalWeight = exp(-τ * prefixCost) * reuseScore`. -/
theorem condMarginalWeight_eq_prefix_mul_reuseScore {n d k m : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    (hm : m < n) (pref : Fin m → Fin d) (u : WindowState k d)
    (hu : WindowMatches pref u) (z : Fin d) :
    condMarginalWeight (kNeighborTqudoCost k Qhat) τ hm pref z =
      Real.exp (-τ * prefixCost k Qhat (le_of_lt hm) pref) *
        reuseScore hk Qhat τ hm u z := by
  rw [condMarginalWeight_eq_sum, reuseScore_eq]
  rw [suffixVec_eq_sum_exp hk Qhat τ (m + 1) hm (snocPref pref z) (shiftWindow u z)
    (windowMatches_snocPref hu z)]
  rw [Finset.mul_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun suf _ ↦ joinConfig (le_of_lt hm) pref (consSuf hm z suf))
    ?_ ?_ ?_ ?_
  · intro suf _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp [joinConfig, i.isLt]
    · simp [joinConfig, consSuf]
  · intro s₁ _ s₂ _ hEq
    funext r
    have hi := congrFun hEq ⟨m + 1 + r.val, by omega⟩
    have h1 : ¬(m + 1 + r.val < m) := by omega
    have h2 : ¬(m + 1 + r.val - m = 0) := by omega
    simp only [joinConfig, consSuf, h1, h2, ↓reduceDIte] at hi
    have hidx : (⟨m + 1 + r.val - m - 1, by omega⟩ : Fin (n - (m + 1))) = r := by
      apply Fin.ext; change m + 1 + r.val - m - 1 = r.val; omega
    simpa [hidx] using hi
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨fun r ↦ x ⟨m + 1 + r.val, by omega⟩, Finset.mem_univ _, ?_⟩
    funext i
    unfold joinConfig consSuf
    by_cases him : (i : ℕ) < m
    · simp only [him, ↓reduceDIte]
      exact (hx.1 ⟨(i : ℕ), him⟩).symm
    · by_cases hiEq : (i : ℕ) = m
      · have hsub : (i : ℕ) - m = 0 := by omega
        simp only [him, hsub, ↓reduceDIte]
        have hfin : (⟨m, hm⟩ : Fin n) = i := Fin.ext hiEq.symm
        rw [← hfin, hx.2]
      · have hsub : ¬((i : ℕ) - m = 0) := by omega
        simp only [him, hsub, ↓reduceDIte]
        congr 1; apply Fin.ext; change m + 1 + ((i : ℕ) - m - 1) = (i : ℕ); omega
  · intro suf _
    rw [exp_row_mul_exp_suffix hm Qhat τ pref u hu z suf, ← Real.exp_add,
      kNeighborTqudoCost_joinConfig]
    congr 1; ring

/-- Comparing conditioned marginals at step `m` is completely equivalent to comparing
local `reuseScore` values (avoiding re-contraction of the tensor network;
`main.tex:341, 380`). -/
theorem condMarginalWeight_le_iff_reuseScore_le {n d k m : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    (hm : m < n) (pref : Fin m → Fin d) (u : WindowState k d)
    (hu : WindowMatches pref u) (z₁ z₂ : Fin d) :
    condMarginalWeight (kNeighborTqudoCost k Qhat) τ hm pref z₁ ≤
      condMarginalWeight (kNeighborTqudoCost k Qhat) τ hm pref z₂ ↔
    reuseScore hk Qhat τ hm u z₁ ≤ reuseScore hk Qhat τ hm u z₂ := by
  rw [condMarginalWeight_eq_prefix_mul_reuseScore hk Qhat τ hm pref u hu z₁,
    condMarginalWeight_eq_prefix_mul_reuseScore hk Qhat τ hm pref u hu z₂]
  exact mul_le_mul_iff_right₀ (Real.exp_pos _)

/-- At `m = 0`, the matrix-vector method recovers the exact first-variable marginal
`ω^0_j(τ)` (`main.tex:337-349`). -/
theorem matrixMethod_firstMarginal_eq_marginalWeight {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (hn : 0 < n)
    (u : WindowState k d) (j : Fin d) :
    reuseScore hk Qhat τ hn u j =
      marginalWeight (kNeighborTqudoCost k Qhat) τ ⟨0, hn⟩ j := by
  have hu : WindowMatches (Fin.elim0 : Fin 0 → Fin d) u := by
    intro s hs; omega
  have h := condMarginalWeight_eq_prefix_mul_reuseScore hk Qhat τ hn Fin.elim0 u hu j
  rw [condMarginalWeight_zero_eq_marginalWeight] at h
  have hp0 : prefixCost k Qhat (Nat.zero_le n) (Fin.elim0 : Fin 0 → Fin d) = 0 := by
    simp [prefixCost]
  rw [hp0, mul_zero, Real.exp_zero, one_mul] at h
  exact h.symm

/-- Exact equivalence of the matrix-vector method and the staircase tensor network method
(`main.tex:337-349, 558`: "both tensor network implementations obtain exactly the same
result"). -/
theorem matrixMethod_eq_staircaseTN {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (hn : 0 < n)
    (u : WindowState k d) (j : Fin d) :
    reuseScore hk Qhat τ hn u j =
      (staircaseTN k Qhat τ ⟨0, hn⟩ j).contraction := by
  rw [matrixMethod_firstMarginal_eq_marginalWeight, staircaseTN_contraction]

/-- The bottom-to-top matrix-vector chain evaluated at `l = 0` equals the full partition
function `Z(τ)` of `kNeighborTqudoCost k Qhat`. -/
theorem suffixVec_zero_eq_partitionFunction {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (u : WindowState k d) :
    suffixVec hk Qhat τ 0 u =
      partitionFunction (kNeighborTqudoCost k Qhat) τ := by
  have hu : WindowMatches (Fin.elim0 : Fin 0 → Fin d) u := by
    intro s hs; omega
  rw [suffixVec_eq_sum_exp hk Qhat τ 0 (Nat.zero_le n) Fin.elim0 u hu, partitionFunction_eq_sum]
  refine Finset.sum_bij (fun suf _ ↦ joinConfig (Nat.zero_le n) Fin.elim0 suf)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro s₁ _ s₂ _ hEq
    funext r
    have hi := congrFun hEq ⟨r.val, by omega⟩
    simpa [joinConfig] using hi
  · intro x _
    refine ⟨fun r ↦ x ⟨r.val, by omega⟩, Finset.mem_univ _, ?_⟩
    funext i; simp [joinConfig]
  · intro suf _
    have hp0 : prefixCost k Qhat (Nat.zero_le n) (Fin.elim0 : Fin 0 → Fin d) = 0 := by
      simp [prefixCost]
    have hsplit := kNeighborTqudoCost_joinConfig k Qhat (Nat.zero_le n) Fin.elim0 suf
    rw [hp0, zero_add] at hsplit
    rw [hsplit]

end Papers.arxiv_2603_28065

end
