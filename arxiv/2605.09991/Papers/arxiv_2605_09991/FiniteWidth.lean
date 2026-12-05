module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhao Zhang, Sungyoon Kim, Erica Zhang,
   Yiqi Jiang, Mert Pilanci, "Optimizer-Induced Mode Connectivity: From AdamW to Muon",
   arXiv:2605.09991 (v1), https://arxiv.org/abs/2605.09991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09991.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite-Width Connectivity and Component Characterization (`arXiv:2605.09991v1`)

Path-connectivity and finiteness of connected components of the two-layer ReLU zero-loss set,
disjoint-component path-barrier criteria, exact connected-component decomposition and counts at
width `m = 2` for stacked data `X = [A; -A]` and positive targets `y > 0`, and closed-form
componentwise infima of `maxRegNorm` and `opRegNorm` on `C(p, q)` for Fangzhao Zhang, Sungyoon Kim,
Erica Zhang, Yiqi Jiang, and Mert Pilanci, *Optimizer-Induced Mode Connectivity: From AdamW to Muon*
(`arXiv:2605.09991v1`), formalized under standard Lean axioms.

## Main declarations

- `connectedComponentIn_zeroLossSet_eq_pathComponentIn`, `finite_connectedComponents_zeroLossSet`,
  `prop2_connectivity`, `prop2_connectivity_components`: path-connectivity and finiteness of
  connected components of `zeroLossSet`, plus intra-optimizer path existence and inter-optimizer
  path obstruction when regularized sets lie in distinct components.
- `stackNeg`, `prop1_barrier`, `signedTarget`, `compSet`, `swapNeurons`,
  `swapConnectedComponents`, `swapComponentSetoid`, `appxp2_connectedComponentChar`: width-2
  orthogonality barrier and component counts `2 ^ d` (ordered) and `2 ^ (d - 1)` (modulo neuron
  permutation).
- `compPairSet`, `regInf_compPair`, `regOp_compPair`, `regOp_compPair_eq_max_norm`: closed-form
  `maxRegNorm` and `opRegNorm` infima on `C(p, q)`.

## Source correspondence

- `neurips_2026.tex`, `\label{prop2:connectivity}` (lines 604–607
  and 1557–1610), `\label{prop1:barrier}` (lines 1613–1639), `\label{appxp2:connectedcomponentchar}`
  (lines 1643–1835), and the unlabelled proposition on `\mathcal{C}(p, q)` (lines 1856–2067).

## Formalization Notes

None.
-/
@[expose] public section
namespace Papers.arxiv_2605_09991
open Set Function
open scoped Matrix
/-! ### 1. Path-Connectivity of Components of `zeroLossSet` -/
section ZeroLossComponents
private abbrev RawIdx (ιN : Type*) (m : ℕ) := Finset (Fin m) × (Fin m → Bool) × (Fin m → ιN → Bool)
private def rawPiece {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ)
    (c : RawIdx ιN m) : Set (Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) :=
  { p ∈ zeroLossSet X y m | (∀ j ∉ c.1, p.2 j = 0) ∧ (∀ j ∈ c.1,
    (if c.2.1 j then 0 < p.2 j else p.2 j < 0) ∧ actPattern X (weightCol p.1 j) = c.2.2 j) }
private lemma iUnion_rawPiece_eq {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ)
    (m : ℕ) : (⋃ c : RawIdx ιN m, rawPiece X y m c) = zeroLossSet X y m := by
  classical
  refine Subset.antisymm (iUnion_subset fun _ _ hp ↦ hp.1) fun ⟨W, α⟩ hp ↦ mem_iUnion.mpr
    ⟨(Finset.univ.filter (α · ≠ 0), fun j ↦ decide (0 < α j), fun j ↦ actPattern X (weightCol W j)),
      hp, fun j hj ↦ by simpa using hj, fun j hj ↦ ⟨?_, rfl⟩⟩
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp hj).2 with h | h <;> simp [h]
private def shrinkMat {ιD : Type*} {m : ℕ} (S : Finset (Fin m)) (W : Matrix ιD (Fin m) ℝ)
    (t : ℝ) : Matrix ιD (Fin m) ℝ := Matrix.of fun i j ↦ if j ∈ S then W i j else (1 - t) * W i j
private lemma weightCol_shrinkMat {ιD : Type*} {m : ℕ} {S : Finset (Fin m)}
    (W : Matrix ιD (Fin m) ℝ) {t : ℝ} {j : Fin m} (hj : j ∈ S) :
    weightCol (shrinkMat S W t) j = weightCol W j := by ext k; simp [shrinkMat, hj]
private lemma shrinkMat_mem {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ)
    {m : ℕ} (S : Finset (Fin m)) {W : Matrix ιD (Fin m) ℝ} {α : Fin m → ℝ}
    (hp : (W, α) ∈ zeroLossSet X y m) (hz : ∀ j ∉ S, α j = 0) (t : ℝ) :
    (shrinkMat S W t, α) ∈ zeroLossSet X y m := by
  rw [mem_zeroLossSet_iff, ← mem_zeroLossSet_iff.mp hp]; ext i; simp only [twoLayerReLU_eq_sum_col]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : j ∈ S <;> [rw [weightCol_shrinkMat W hj]; simp [hz j hj]]
private lemma joinedIn_shrinkMat {ιD : Type*} {m : ℕ} (S : Finset (Fin m))
    (W : Matrix ιD (Fin m) ℝ) (α : Fin m → ℝ) (F : Set (Matrix ιD (Fin m) ℝ × (Fin m → ℝ)))
    (hF : ∀ t, (shrinkMat S W t, α) ∈ F) : JoinedIn F (W, α) (shrinkMat S W 1, α) :=
  JoinedIn.ofLine (((continuous_matrix fun _ j ↦ by
    simp only [shrinkMat, Matrix.of_apply]; split_ifs <;> fun_prop).prodMk
    continuous_const).continuousOn) (Prod.ext (Matrix.ext fun _ _ ↦ by simp [shrinkMat]) rfl) rfl
    fun _ ⟨t, _, h⟩ ↦ h ▸ hF t
private lemma signPattern_of_rawPiece {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    {y : ιN → ℝ} {m : ℕ} {c : RawIdx ιN m} {W : Matrix ιD (Fin m) ℝ} {α : Fin m → ℝ}
    (h : (W, α) ∈ rawPiece X y m c) {j : Fin m} (hj : j ∈ c.1) (i : ιN) :
    if c.2.2 j i then 0 ≤ (X *ᵥ weightCol W j) i else (X *ᵥ weightCol W j) i ≤ 0 := by
  have hi := congrFun (h.2.2 j hj).2 i; rcases hD : c.2.2 j i with _ | _
  exacts [((actPattern_eq_false_iff X _ i).mp (hi.trans hD)).le,
    (actPattern_def X _ i).mp (hi.trans hD)]
private lemma actPattern_convex_combo {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    {D : ιN → Bool} {u₀ u₁ : ιD → ℝ} (hu₀ : actPattern X u₀ = D) (hu₁ : actPattern X u₁ = D)
    {t : ℝ} (ht : t ∈ unitInterval) : actPattern X ((1 - t) • u₀ + t • u₁) = D := by
  ext i; have hlin : (X *ᵥ ((1 - t) • u₀ + t • u₁)) i =
      (1 - t) * (X *ᵥ u₀) i + t * (X *ᵥ u₁) i := by simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  rcases hD : D i with _ | _
  · have h0 := (actPattern_eq_false_iff X u₀ i).mp ((congrFun hu₀ i).trans hD)
    have h1 := (actPattern_eq_false_iff X u₁ i).mp ((congrFun hu₁ i).trans hD)
    exact (actPattern_eq_false_iff X _ i).mpr <| hlin ▸ (eq_or_lt_of_le ht.1).elim
      (fun e ↦ by subst e; linarith) fun hp ↦ add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h0.le) (mul_neg_of_pos_of_neg hp h1)
  · exact (actPattern_def X _ i).mpr <| hlin ▸ add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.2) ((actPattern_def X u₀ i).mp ((congrFun hu₀ i).trans hD)))
      (mul_nonneg ht.1 ((actPattern_def X u₁ i).mp ((congrFun hu₁ i).trans hD)))
private lemma col_interp_sign_relu {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    {spos : Bool} {D : ιN → Bool} {w₀ w₁ : ιD → ℝ} {α₀ α₁ : ℝ}
    (hs₀ : if spos then 0 < α₀ else α₀ < 0) (hs₁ : if spos then 0 < α₁ else α₁ < 0)
    (hD₀ : ∀ i, if D i then 0 ≤ (X *ᵥ w₀) i else (X *ᵥ w₀) i ≤ 0)
    (hD₁ : ∀ i, if D i then 0 ≤ (X *ᵥ w₁) i else (X *ᵥ w₁) i ≤ 0) {t : ℝ} (ht : t ∈ unitInterval) :
    let αt := (1 - t) * α₀ + t * α₁; let ut := (1 - t) • (|α₀| • w₀) + t • (|α₁| • w₁)
    (if spos then 0 < αt else αt < 0) ∧ αt ≠ 0 ∧ ∀ i, relu ((X *ᵥ (|αt|⁻¹ • ut)) i) * αt =
      (1 - t) * (relu ((X *ᵥ w₀) i) * α₀) + t * (relu ((X *ᵥ w₁) i) * α₁) := by
  intro αt ut; let ε : ℝ := if spos then 1 else -1
  have habs : ∀ {a : ℝ}, (if spos then 0 < a else a < 0) → 0 < ε * a ∧ a = ε * |a| ∧ a ≠ 0 :=
    fun {a} ha ↦ by rcases spos <;> simp only [ε, Bool.false_eq_true, ↓reduceIte] at ha ⊢ <;>
      [rw [abs_of_neg ha]; rw [abs_of_pos ha]] <;> exact ⟨by linarith, by ring, by linarith⟩
  obtain ⟨h0, hα0, _⟩ := habs hs₀; obtain ⟨h1, hα1, _⟩ := habs hs₁
  have hpos : if spos then 0 < αt else αt < 0 := by
    have hεt : 0 < ε * αt := by
      rw [show ε * αt = (1 - t) * (ε * α₀) + t * (ε * α₁) by dsimp [αt]; ring]
      exact (eq_or_lt_of_le ht.1).elim (fun e ↦ by subst e; linarith) fun hp ↦
        add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) h0.le) (mul_pos hp h1)
    rcases spos <;> simp only [ε, Bool.false_eq_true, ↓reduceIte] at hεt ⊢ <;> linarith
  obtain ⟨_, hαt, hαt0⟩ := habs hpos; refine ⟨hpos, hαt0, fun i ↦ ?_⟩
  have hlin : (X *ᵥ ut) i = (1 - t) * |α₀| * (X *ᵥ w₀) i + t * |α₁| * (X *ᵥ w₁) i := by
    simp [ut, Matrix.mulVec_add, Matrix.mulVec_smul]; ring
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, relu_pos_smul (by positivity), hlin]
  have h0i := hD₀ i; have h1i := hD₁ i
  have hm0 := mul_nonneg (sub_nonneg.mpr ht.2) (abs_nonneg α₀)
  have hm1 := mul_nonneg ht.1 (abs_nonneg α₁)
  rcases hD : D i with _ | _ <;> simp only [hD, Bool.false_eq_true, ↓reduceIte] at h0i h1i
  · rw [relu_of_nonpos h0i, relu_of_nonpos h1i, relu_of_nonpos (by nlinarith)]; ring
  · rw [relu_of_nonneg h0i, relu_of_nonneg h1i, relu_of_nonneg (by nlinarith),
      mul_right_comm |αt|⁻¹ _ αt, (inv_mul_eq_iff_eq_mul₀ (abs_ne_zero.mpr hαt0)).mpr
        (hαt.trans (mul_comm _ _))]
    linear_combination -(1 - t) * (X *ᵥ w₀) i * hα0 - t * (X *ᵥ w₁) i * hα1
private def clSet {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (m : ℕ) (c : RawIdx ιN m) :
    Set (Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) :=
  { r | (∀ j ∉ c.1, r.2 j = 0) ∧ (∀ j ∈ c.1, if c.2.1 j then 0 ≤ r.2 j else r.2 j ≤ 0) ∧
    (∀ j ∈ c.1, ∀ i : ιN,
      if c.2.2 j i then 0 ≤ (X *ᵥ weightCol r.1 j) i else (X *ᵥ weightCol r.1 j) i ≤ 0) }
private lemma rawPiece_subset_clSet {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    (y : ιN → ℝ) (m : ℕ) (c : RawIdx ιN m) : rawPiece X y m c ⊆ clSet X m c := fun _ hr ↦
  ⟨hr.2.1, fun j hj ↦ by have h0 := (hr.2.2 j hj).1; split_ifs at h0 ⊢ <;> exact h0.le,
    fun j hj i ↦ signPattern_of_rawPiece X hr hj i⟩
private lemma isClosed_clSet {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (m : ℕ)
    (c : RawIdx ιN m) : IsClosed (clSet X m c) := by
  have hr j : Continuous fun r : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) ↦ r.2 j :=
    (continuous_apply j).comp continuous_snd
  have hle {f : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ} (b : Bool) (hf : Continuous f) :
      IsClosed { r | if b then 0 ≤ f r else f r ≤ 0 } := by
    cases b <;> [exact isClosed_le hf continuous_const; exact isClosed_le continuous_const hf]
  simp only [clSet, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_eq (hr j) continuous_const).inter
    ((isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ hle _ (hr j)).inter
      (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun i ↦ hle _ (by
        simp only [Matrix.mulVec, dotProduct, weightCol_apply]; fun_prop)))
private lemma shrinkMat_mem_rawPiece {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    (y : ιN → ℝ) {m : ℕ} {c : RawIdx ιN m} {S : Finset (Fin m)} (hSc : c.1 ⊆ S)
    {W : Matrix ιD (Fin m) ℝ} {α : Fin m → ℝ} (hp : (W, α) ∈ rawPiece X y m c) (t : ℝ) :
    (shrinkMat S W t, α) ∈ rawPiece X y m c :=
  ⟨shrinkMat_mem X y S hp.1 (fun j hj ↦ hp.2.1 j fun hc ↦ hj (hSc hc)) t, hp.2.1,
    fun j hj ↦ by rw [weightCol_shrinkMat W (hSc hj)]; exact hp.2.2 j hj⟩
private lemma joinedIn_clSet_to_rawPiece {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    (y : ιN → ℝ) (m : ℕ) (c : RawIdx ιN m) {W W' : Matrix ιD (Fin m) ℝ} {α α' : Fin m → ℝ}
    (hpO : (W, α) ∈ zeroLossSet X y m) (hp_cl : (W, α) ∈ clSet X m c)
    (hq' : (W', α') ∈ rawPiece X y m c) :
    let q'₀ := (shrinkMat c.1 W' 1, α')
    q'₀ ∈ rawPiece X y m c ∧ JoinedIn (zeroLossSet X y m) (W, α) q'₀ ∧
      ((W, α) ∈ rawPiece X y m c → JoinedIn (rawPiece X y m c) (W, α) q'₀) := by
  classical
  intro q'₀; let S₁ := c.1.filter (α · ≠ 0); let W₁ := shrinkMat S₁ W 1
  have hS₁ : S₁ ⊆ c.1 := Finset.filter_subset _ _
  have hq'₀ : q'₀ ∈ rawPiece X y m c := shrinkMat_mem_rawPiece X y Subset.rfl hq' 1
  have hz₁ : ∀ j ∉ S₁, α j = 0 := fun j hj ↦ if h : j ∈ c.1 then
    by_contra fun hn ↦ hj (Finset.mem_filter.mpr ⟨h, hn⟩) else hp_cl.1 j h
  have hp1 := joinedIn_shrinkMat S₁ W α (zeroLossSet X y m) (shrinkMat_mem X y S₁ hpO hz₁)
  let αt : ℝ → Fin m → ℝ := fun t j ↦ if j ∈ S₁ then (1 - t) * α j + t * α' j else √t * α' j
  let ut (t : ℝ) j := (1 - t) • (|α j| • weightCol W₁ j) + t • (|α' j| • weightCol q'₀.1 j)
  let Wt : ℝ → Matrix ιD (Fin m) ℝ := fun t ↦ Matrix.of fun i j ↦
    if j ∈ S₁ then |αt t j|⁻¹ * ut t j i else √t * q'₀.1 i j
  let rhs : ℝ → Fin m → ιN → ℝ := fun t j i ↦ (1 - t) * (relu ((X *ᵥ weightCol W₁ j) i) * α j) +
    t * (relu ((X *ᵥ weightCol q'₀.1 j) i) * α' j)
  have hcol : ∀ {t : ℝ}, t ∈ unitInterval → ∀ {j : Fin m}, j ∈ S₁ →
      (if c.2.1 j then 0 < αt t j else αt t j < 0) ∧ αt t j ≠ 0 ∧
      ∀ i, relu ((X *ᵥ (|αt t j|⁻¹ • ut t j)) i) * αt t j = rhs t j i := fun {t} ht {j} hj ↦ by
    have hs : if c.2.1 j then 0 < α j else α j < 0 := by
      have hne := (Finset.mem_filter.mp hj).2; have hle := hp_cl.2.1 j (hS₁ hj)
      split_ifs at hle ⊢ <;> [exact lt_of_le_of_ne hle hne.symm; exact lt_of_le_of_ne hle hne]
    simpa only [αt, rhs, hj, ↓reduceIte] using col_interp_sign_relu X hs (hq'₀.2.2 j (hS₁ hj)).1
      (fun i ↦ by rw [weightCol_shrinkMat W hj]; exact hp_cl.2.2 j (hS₁ hj) i)
      (signPattern_of_rawPiece X hq'₀ (hS₁ hj)) ht
  have hcont : ContinuousOn (fun t ↦ (Wt t, αt t)) unitInterval :=
    (continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun j ↦ by
      by_cases hj : j ∈ S₁ <;> simp only [Wt, hj, ↓reduceIte, Matrix.of_apply]
      · have hca : Continuous (αt · j) := by simp only [αt, hj, ↓reduceIte]; fun_prop
        exact (hca.abs.continuousOn.inv₀ fun t ht ↦ abs_ne_zero.mpr (hcol ht hj).2.1).mul
          (by dsimp [ut]; fun_prop)
      · exact (Real.continuous_sqrt.mul continuous_const).continuousOn).prodMk
      (continuousOn_pi.mpr fun j ↦ by by_cases hj : j ∈ S₁ <;> simp only [αt, hj, ↓reduceIte] <;>
        [fun_prop; exact (Real.continuous_sqrt.mul continuous_const).continuousOn])
  have h0 : (Wt 0, αt 0) = (W₁, α) := Prod.ext (Matrix.ext fun i j ↦ by
    by_cases hj : j ∈ S₁ <;> [simp [Wt, αt, ut, hj, abs_ne_zero.mpr (Finset.mem_filter.mp hj).2];
      simp [Wt, W₁, shrinkMat, hj]]) (funext fun j ↦ by by_cases hj : j ∈ S₁ <;> simp [αt, hj, hz₁])
  have h1 : (Wt 1, αt 1) = q'₀ := Prod.ext (Matrix.ext fun i j ↦ by
    by_cases hj : j ∈ S₁ <;> [simp [Wt, αt, ut, hj, inv_mul_cancel_left₀ (abs_ne_zero.mpr
      (by simpa [αt, hj] using (hcol unitInterval.one_mem hj).2.1))]; simp [Wt, hj]])
    (funext fun j ↦ by by_cases hj : j ∈ S₁ <;> simp [αt, hj, q'₀])
  have hWt : ∀ {t j}, j ∈ S₁ → weightCol (Wt t) j = |αt t j|⁻¹ • ut t j :=
    fun hj ↦ by ext k; simp [Wt, hj]
  have hzl : ∀ {t : ℝ}, t ∈ unitInterval → (Wt t, αt t) ∈ zeroLossSet X y m := fun {t} ht ↦ by
    rw [mem_zeroLossSet_iff]; ext i
    have hci : ∀ j, relu ((X *ᵥ weightCol (Wt t) j) i) * αt t j = rhs t j i := fun j ↦ by
      by_cases hj : j ∈ S₁
      · rw [hWt hj]; exact (hcol ht hj).2.2 i
      · rw [show weightCol (Wt t) j = √t • weightCol q'₀.1 j from by ext k; simp [Wt, hj],
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, relu_pos_smul (Real.sqrt_nonneg _)]
        simp only [rhs, αt, hj, ↓reduceIte, hz₁ j hj, mul_zero, zero_add]
        rw [mul_right_comm √t, ← mul_assoc √t, Real.mul_self_sqrt ht.1]; ring
    have hy1 := congrFun (mem_zeroLossSet_iff.mp hp1.target_mem) i
    have hyq := congrFun (mem_zeroLossSet_iff.mp hq'₀.1) i
    simp only [twoLayerReLU_eq_sum_col] at hy1 hyq ⊢
    simp_rw [hci, rhs, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hy1, hyq]; ring
  refine ⟨hq'₀, hp1.trans (JoinedIn.ofLine hcont h0 h1 fun _ ⟨t, ht, h⟩ ↦ h ▸ hzl ht),
    fun hp_raw ↦ ?_⟩
  have hS₁_all : c.1 ⊆ S₁ := fun j hj ↦ Finset.mem_filter.mpr ⟨hj, by
    have h0 := (hp_raw.2.2 j hj).1; split_ifs at h0 <;> linarith⟩
  refine (joinedIn_shrinkMat S₁ W α _ (shrinkMat_mem_rawPiece X y hS₁_all hp_raw)).trans
    (JoinedIn.ofLine hcont h0 h1 fun _ ⟨t, ht, h⟩ ↦ h ▸ ⟨hzl ht, fun j hj ↦ by
      simp only [αt, show j ∉ S₁ from fun h ↦ hj (hS₁ h), ↓reduceIte]
      exact mul_eq_zero_of_right _ (hq'.2.1 j hj), fun j hj ↦ ⟨(hcol ht (hS₁_all hj)).1, by
        have hjS := hS₁_all hj
        rw [hWt hjS, actPattern_smul_of_pos X (inv_pos.mpr (abs_pos.mpr (hcol ht hjS).2.1))]
        exact actPattern_convex_combo X (by rw [actPattern_smul_of_pos X (abs_pos.mpr
          (Finset.mem_filter.mp hjS).2), weightCol_shrinkMat W hjS, (hp_raw.2.2 j hj).2])
          (by rw [actPattern_smul_of_pos X (abs_pos.mpr (by simpa [αt, hjS] using
            (hcol unitInterval.one_mem hjS).2.1)), (hq'₀.2.2 j hj).2]) ht⟩⟩)
private lemma isPathConnected_rawPiece {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    (y : ιN → ℝ) (m : ℕ) (c : RawIdx ιN m) (hne : (rawPiece X y m c).Nonempty) :
    IsPathConnected (rawPiece X y m c) := let ⟨⟨_, _⟩, hp₀⟩ := hne
  ⟨_, hp₀, fun ⟨W₁, α₁⟩ hq ↦ ((joinedIn_clSet_to_rawPiece X y m c hp₀.1
    (rawPiece_subset_clSet X y m c hp₀) hq).2.2 hp₀).trans (joinedIn_shrinkMat c.1 W₁ α₁
      (rawPiece X y m c) (shrinkMat_mem_rawPiece X y Subset.rfl hq)).symm⟩
private lemma connectedComponent_zeroLossSet_eq_pathComponent {ιN ιD : Type*}
    [Finite ιN] [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ)
    (x : ↥(zeroLossSet X y m)) : connectedComponent x = pathComponent x := by
  classical
  let P : RawIdx ιN m → Set ↥(zeroLossSet X y m) := fun c ↦ Subtype.val ⁻¹' rawPiece X y m c
  have hpc_piece c a (ha : a ∈ P c) b (hb : b ∈ P c) : Joined a b :=
    (joinedIn_iff_joined a.2 b.2).mp (((isPathConnected_rawPiece X y m c ⟨a.1, ha⟩).joinedIn
      a.1 ha b.1 hb).mono fun _ h ↦ h.1)
  have hpc_eq (z : ↥(zeroLossSet X y m)) : pathComponent z =
      ⋃ c ∈ { c : RawIdx ιN m | (P c ∩ pathComponent z).Nonempty }, P c := Set.ext fun w ↦
    ⟨fun hw ↦ let ⟨c, hc⟩ := mem_iUnion.mp ((iUnion_rawPiece_eq X y m).symm.subset w.2)
      mem_biUnion ⟨w, hc, hw⟩ hc,
      fun hw ↦ let ⟨c, ⟨_, uP, uC⟩, wP⟩ := mem_iUnion₂.mp hw; uC.trans (hpc_piece c _ uP w wP)⟩
  have hclosed_pc (z : ↥(zeroLossSet X y m)) : IsClosed (pathComponent z) :=
    closure_subset_iff_isClosed.mp <| by
      rw [hpc_eq z, (Set.toFinite { c | (P c ∩ pathComponent z).Nonempty }).closure_biUnion]
      intro w hw; rcases mem_iUnion₂.mp hw with ⟨c, ⟨u, huP, huC⟩, hwclos⟩
      have hj := joinedIn_clSet_to_rawPiece X y m c w.2 (closure_minimal (rawPiece_subset_clSet
        X y m c) (isClosed_clSet X m c) (closure_mono (image_preimage_subset _ _)
        (image_closure_subset_closure_image continuous_subtype_val ⟨w, hwclos, rfl⟩))) huP
      rw [← hpc_eq z]; exact huC.trans (((joinedIn_iff_joined w.2 hj.1.1).mp hj.2.1).trans
        (hpc_piece c ⟨_, hj.1.1⟩ hj.1 u huP)).symm
  have hopen_pc : IsOpen (pathComponent x) := isClosed_compl_iff.mp <| by
    rw [show (pathComponent x)ᶜ = ⋃₀ { S | ∃ w ∉ pathComponent x, S = pathComponent w } by
      ext w; exact ⟨fun hw ↦ ⟨pathComponent w, ⟨w, hw, rfl⟩, mem_pathComponent_self w⟩,
        fun ⟨_, ⟨_, hu, rfl⟩, hwu⟩ hwx ↦ hu (hwx.trans hwu.symm)⟩]
    exact ((Set.finite_range fun J : Set (RawIdx ιN m) ↦ ⋃ c ∈ J, P c).subset
      (by rintro _ ⟨w, _, rfl⟩; exact ⟨_, (hpc_eq w).symm⟩)).isClosed_sUnion
      (by rintro _ ⟨w, _, rfl⟩; exact hclosed_pc w)
  exact Subset.antisymm (isPreconnected_connectedComponent.subset_isClopen
    ⟨hclosed_pc x, hopen_pc⟩ ⟨x, mem_connectedComponent, mem_pathComponent_self x⟩)
    (pathComponent_subset_component x)
/-- Every connected component of `zeroLossSet X y m` equals its path component. -/
theorem connectedComponentIn_zeroLossSet_eq_pathComponentIn {ιN ιD : Type*}
    [Finite ιN] [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ)
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) :
    connectedComponentIn (zeroLossSet X y m) p = pathComponentIn (zeroLossSet X y m) p := by
  by_cases hpO : p ∈ zeroLossSet X y m
  · have hpc := connectedComponent_zeroLossSet_eq_pathComponent X y m ⟨p, hpO⟩
    ext z; rw [connectedComponentIn_eq_image hpO]
    exact ⟨fun ⟨⟨_, _⟩, hw, rfl⟩ ↦ (joinedIn_iff_joined hpO _).mpr (hpc ▸ hw),
      fun hz ↦ ⟨⟨z, hz.target_mem⟩, hpc ▸ (joinedIn_iff_joined hpO _).mp hz, rfl⟩⟩
  · rw [connectedComponentIn_eq_empty hpO]; ext q; exact ⟨False.elim, fun h ↦ hpO h.source_mem⟩
/-- The zero-loss set `zeroLossSet X y m` has finitely many connected components. -/
theorem finite_connectedComponents_zeroLossSet {ιN ιD : Type*} [Finite ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ) :
    Finite (ConnectedComponents (zeroLossSet X y m)) := by
  classical
  refine Finite.of_surjective (fun c : { c : RawIdx ιN m // (rawPiece X y m c).Nonempty } ↦
    ConnectedComponents.mk ⟨c.2.some, c.2.some_mem.1⟩) fun ycc ↦ ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe ycc
  obtain ⟨c, hc⟩ := mem_iUnion.mp ((iUnion_rawPiece_eq X y m).symm.subset x.2)
  have hne : (rawPiece X y m c).Nonempty := ⟨x.1, hc⟩
  exact ⟨⟨c, hne⟩, ConnectedComponents.coe_eq_coe'.mpr (pathComponent_subset_component _
    ((joinedIn_iff_joined x.2 hne.some_mem.1).mp (((isPathConnected_rawPiece X y m c
      ⟨x.1, hc⟩).joinedIn x.1 hc hne.some hne.some_mem).mono fun _ h ↦ h.1)))⟩
/-- If `twoLayerRegSolSet X y R₁ lam₁` and `twoLayerRegSolSet X y R₂ lam₂` lie in distinct
connected components of `zeroLossSet X y m`, then every pair in the same regularized set is joined
in `zeroLossSet X y m` while no continuous path in `zeroLossSet X y m` links the two sets. -/
theorem prop2_connectivity {ιN ιD : Type*} [Finite ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ) (p₀ q₀ : Matrix ιD (Fin m) ℝ × (Fin m → ℝ))
    (hp₀ : p₀ ∈ zeroLossSet X y m) (hq₀ : q₀ ∈ zeroLossSet X y m)
    (hneq : connectedComponentIn (zeroLossSet X y m) p₀ ≠
      connectedComponentIn (zeroLossSet X y m) q₀)
    {R₁ R₂ : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ} {lam₁ lam₂ : ℝ}
    (hR₁ : twoLayerRegSolSet X y R₁ lam₁ ⊆ connectedComponentIn (zeroLossSet X y m) p₀)
    (hR₂ : twoLayerRegSolSet X y R₂ lam₂ ⊆ connectedComponentIn (zeroLossSet X y m) q₀) :
    (∀ a ∈ twoLayerRegSolSet X y R₁ lam₁, ∀ b ∈ twoLayerRegSolSet X y R₁ lam₁,
      JoinedIn (zeroLossSet X y m) a b) ∧
    (∀ a ∈ twoLayerRegSolSet X y R₂ lam₂, ∀ b ∈ twoLayerRegSolSet X y R₂ lam₂,
      JoinedIn (zeroLossSet X y m) a b) ∧
    (∀ a ∈ twoLayerRegSolSet X y R₁ lam₁, ∀ b ∈ twoLayerRegSolSet X y R₂ lam₂,
      ¬ JoinedIn (zeroLossSet X y m) a b) := by
  have hpc := connectedComponentIn_zeroLossSet_eq_pathComponentIn X y m
  refine ⟨fun a ha b hb ↦ ((hpc p₀).subset (hR₁ ha)).symm.trans ((hpc p₀).subset (hR₁ hb)),
    fun a ha b hb ↦ ((hpc q₀).subset (hR₂ ha)).symm.trans ((hpc q₀).subset (hR₂ hb)),
    fun a ha b hb hab ↦ hneq ?_⟩
  have hq := (hpc p₀).symm.subset (((hpc p₀).subset (hR₁ ha)).trans
    (hab.trans ((hpc q₀).subset (hR₂ hb)).symm))
  rw [connectedComponentIn_eq_image hp₀] at hq; rcases hq with ⟨⟨w, _⟩, hw, rfl⟩
  rw [connectedComponentIn_eq_image hp₀, connectedComponentIn_eq_image hq₀,
    connectedComponent_eq hw]
/-- Formulation of `prop2_connectivity` directly over distinct elements `C₁ ≠ C₂` of
`ConnectedComponents ↥(zeroLossSet X y m)`. -/
theorem prop2_connectivity_components {ιN ιD : Type*} [Finite ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ)
    (C₁ C₂ : ConnectedComponents ↥(zeroLossSet X y m)) (hneq : C₁ ≠ C₂)
    {R₁ R₂ : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ} {lam₁ lam₂ : ℝ}
    (hR₁ : twoLayerRegSolSet X y R₁ lam₁ ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {C₁}))
    (hR₂ : twoLayerRegSolSet X y R₂ lam₂ ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {C₂})) :
    (∀ a ∈ twoLayerRegSolSet X y R₁ lam₁, ∀ b ∈ twoLayerRegSolSet X y R₁ lam₁,
      JoinedIn (zeroLossSet X y m) a b) ∧
    (∀ a ∈ twoLayerRegSolSet X y R₂ lam₂, ∀ b ∈ twoLayerRegSolSet X y R₂ lam₂,
      JoinedIn (zeroLossSet X y m) a b) ∧
    (∀ a ∈ twoLayerRegSolSet X y R₁ lam₁, ∀ b ∈ twoLayerRegSolSet X y R₂ lam₂,
      ¬ JoinedIn (zeroLossSet X y m) a b) := by
  obtain ⟨⟨p₀, hp₀⟩, rfl⟩ := ConnectedComponents.surjective_coe C₁
  obtain ⟨⟨q₀, hq₀⟩, rfl⟩ := ConnectedComponents.surjective_coe C₂
  have hcc (z : ↥(zeroLossSet X y m)) :
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z}) =
        connectedComponentIn (zeroLossSet X y m) z.1 := by
    rw [connectedComponentIn_eq_image z.2]
    congr 1; ext x; exact ConnectedComponents.coe_eq_coe'
  rw [hcc] at hR₁ hR₂
  refine prop2_connectivity X y m p₀ q₀ hp₀ hq₀ (fun heq ↦ hneq ?_) hR₁ hR₂
  have hmem : q₀ ∈ connectedComponentIn (zeroLossSet X y m) p₀ :=
    heq ▸ mem_connectedComponentIn hq₀
  rw [connectedComponentIn_eq_image hp₀] at hmem
  rcases hmem with ⟨⟨w, hw⟩, hwp, rfl⟩
  exact (ConnectedComponents.coe_eq_coe'.mpr hwp).symm
end ZeroLossComponents
/-! ### 2. Orthogonality Barrier and Connected Component Characterization -/
section FiniteWidthComponents
/-- Stacked data matrix `[A; -A] : Matrix (ιD ⊕ ιD) ιD ℝ`. -/
def stackNeg {ιD : Type*} (A : Matrix ιD ιD ℝ) : Matrix (ιD ⊕ ιD) ιD ℝ :=
  Matrix.of (Sum.elim A (-A))
theorem stackNeg_def {ιD : Type*} (A : Matrix ιD ιD ℝ) :
    stackNeg A = Matrix.of (Sum.elim A (-A)) := rfl
@[simp, grind =] theorem stackNeg_inl {ιD : Type*} (A : Matrix ιD ιD ℝ) (i j : ιD) :
    stackNeg A (Sum.inl i) j = A i j := rfl
@[simp, grind =] theorem stackNeg_inr {ιD : Type*} (A : Matrix ιD ιD ℝ) (i j : ιD) :
    stackNeg A (Sum.inr i) j = -A i j := rfl
@[simp] theorem stackNeg_mulVec_inl {ιD : Type*} [Fintype ιD] (A : Matrix ιD ιD ℝ) (v : ιD → ℝ)
    (i : ιD) : (stackNeg A *ᵥ v) (Sum.inl i) = (A *ᵥ v) i := by simp [Matrix.mulVec, dotProduct]
@[simp] theorem stackNeg_mulVec_inr {ιD : Type*} [Fintype ιD] (A : Matrix ιD ιD ℝ) (v : ιD → ℝ)
    (i : ιD) : (stackNeg A *ᵥ v) (Sum.inr i) = -(A *ᵥ v) i := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
/-- For `X = stackNeg A`, strictly positive `y`, and width `m = 2`, every
`(W, α) ∈ zeroLossSet (stackNeg A) y 2` satisfies `(A *ᵥ weightCol W j) i ≠ 0` for all `i, j`. -/
theorem prop1_barrier {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (y : Fin d ⊕ Fin d → ℝ)
    (hy : ∀ k, 0 < y k) {W : Matrix (Fin d) (Fin 2) ℝ} {α : Fin 2 → ℝ}
    (hp : (W, α) ∈ zeroLossSet (stackNeg A) y 2) :
    ∀ (i : Fin d) (j : Fin 2), (A *ᵥ weightCol W j) i ≠ 0 := by
  intro i j hz
  have hinl := congrFun (mem_zeroLossSet_iff.mp hp) (Sum.inl i)
  have hinr := congrFun (mem_zeroLossSet_iff.mp hp) (Sum.inr i)
  simp only [twoLayerReLU_eq_sum_col, Fin.sum_univ_two, stackNeg_mulVec_inl,
    stackNeg_mulVec_inr] at hinl hinr
  rcases (le_or_gt 0 ((A *ᵥ weightCol W (1 - j)) i)).elim
    (fun h ↦ Or.inr (relu_of_nonpos (neg_nonpos.mpr h))) (fun h ↦ Or.inl (relu_of_nonpos h.le))
    with h | h <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceSub] at hz h <;>
    simp only [hz, h, relu_zero, zero_mul, neg_zero, add_zero, zero_add] at hinl hinr <;>
    linarith [hy (.inl i), hy (.inr i)]
/-- Signed target vector `y_σ` for `σ : Fin d → Bool`: `y (inl i)` if `σ i`, else `-y (inr i)`. -/
def signedTarget {d : ℕ} (y : Fin d ⊕ Fin d → ℝ) (σ : Fin d → Bool) (i : Fin d) : ℝ :=
  if σ i then y (Sum.inl i) else -y (Sum.inr i)
theorem signedTarget_def {d : ℕ} (y : Fin d ⊕ Fin d → ℝ) (σ : Fin d → Bool) (i : Fin d) :
    signedTarget y σ i = if σ i then y (Sum.inl i) else -y (Sum.inr i) := rfl
@[simp, grind =] theorem signedTarget_of_true {d : ℕ} (y : Fin d ⊕ Fin d → ℝ) {σ : Fin d → Bool}
    {i : Fin d} (h : σ i = true) : signedTarget y σ i = y (Sum.inl i) := by simp [signedTarget, h]
@[simp, grind =] theorem signedTarget_of_false {d : ℕ} (y : Fin d ⊕ Fin d → ℝ) {σ : Fin d → Bool}
    {i : Fin d} (h : σ i = false) : signedTarget y σ i = -y (Sum.inr i) := by simp [signedTarget, h]
/-- Component `C_{σ | -σ}` of the width-2 zero-loss set for `stackNeg A`. -/
def compSet {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (y : Fin d ⊕ Fin d → ℝ)
    (σ : Fin d → Bool) : Set (Matrix (Fin d) (Fin 2) ℝ × (Fin 2 → ℝ)) :=
  { p | 0 < p.2 0 ∧ 0 < p.2 1 ∧ weightCol p.1 0 = (p.2 0)⁻¹ • (A⁻¹ *ᵥ signedTarget y σ) ∧
    weightCol p.1 1 = (p.2 1)⁻¹ • (A⁻¹ *ᵥ signedTarget y (fun i ↦ !σ i)) }
theorem compSet_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (y : Fin d ⊕ Fin d → ℝ)
    (σ : Fin d → Bool) : compSet A y σ = { p | 0 < p.2 0 ∧ 0 < p.2 1 ∧
      weightCol p.1 0 = (p.2 0)⁻¹ • (A⁻¹ *ᵥ signedTarget y σ) ∧
      weightCol p.1 1 = (p.2 1)⁻¹ • (A⁻¹ *ᵥ signedTarget y (fun i ↦ !σ i)) } := rfl
@[simp, grind =] theorem mem_compSet_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {y : Fin d ⊕ Fin d → ℝ} {σ : Fin d → Bool} {p : Matrix (Fin d) (Fin 2) ℝ × (Fin 2 → ℝ)} :
    p ∈ compSet A y σ ↔ 0 < p.2 0 ∧ 0 < p.2 1 ∧
      weightCol p.1 0 = (p.2 0)⁻¹ • (A⁻¹ *ᵥ signedTarget y σ) ∧
      weightCol p.1 1 = (p.2 1)⁻¹ • (A⁻¹ *ᵥ signedTarget y (fun i ↦ !σ i)) := Iff.rfl
/-- Hidden-neuron permutation involution on `Matrix ιD (Fin 2) ℝ × (Fin 2 → ℝ)`. -/
def swapNeurons {ιD : Type*} (p : Matrix ιD (Fin 2) ℝ × (Fin 2 → ℝ)) :
    Matrix ιD (Fin 2) ℝ × (Fin 2 → ℝ) := (Matrix.of (fun i j ↦ p.1 i (1 - j)), fun j ↦ p.2 (1 - j))
theorem swapNeurons_def {ιD : Type*} (p : Matrix ιD (Fin 2) ℝ × (Fin 2 → ℝ)) :
    swapNeurons p = (Matrix.of (fun i j ↦ p.1 i (1 - j)), fun j ↦ p.2 (1 - j)) := rfl
@[simp] theorem swapNeurons_swapNeurons {ιD : Type*} (p : Matrix ιD (Fin 2) ℝ × (Fin 2 → ℝ)) :
    swapNeurons (swapNeurons p) = p :=
  Prod.ext (Matrix.ext fun _ j ↦ by fin_cases j <;> rfl) (funext fun j ↦ by fin_cases j <;> rfl)
theorem continuous_swapNeurons {ιD : Type*} : Continuous (swapNeurons (ιD := ιD)) :=
  (continuous_matrix fun i j ↦ (continuous_apply (1 - j)).comp
    ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_pi fun j ↦ (continuous_apply (1 - j)).comp continuous_snd)
theorem twoLayerReLU_swapNeurons {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    (p : Matrix ιD (Fin 2) ℝ × (Fin 2 → ℝ)) :
    twoLayerReLU X (swapNeurons p).1 (swapNeurons p).2 = twoLayerReLU X p.1 p.2 := by
  ext i; simp only [twoLayerReLU_eq_sum_col, Fin.sum_univ_two, swapNeurons_def]
  exact add_comm (relu ((X *ᵥ weightCol p.1 1) i) * p.2 1) _
theorem mem_zeroLossSet_swapNeurons_iff {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    (y : ιN → ℝ) (p : Matrix ιD (Fin 2) ℝ × (Fin 2 → ℝ)) :
    swapNeurons p ∈ zeroLossSet X y 2 ↔ p ∈ zeroLossSet X y 2 := by simp [twoLayerReLU_swapNeurons]
/-- Neuron-swap homeomorphism on `zeroLossSet X y 2`. -/
def swapZeroLossHomeomorph {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) :
    ↥(zeroLossSet X y 2) ≃ₜ ↥(zeroLossSet X y 2) :=
  have hg : Continuous fun p : ↥(zeroLossSet X y 2) ↦
      (⟨swapNeurons p.1, (mem_zeroLossSet_swapNeurons_iff X y p.1).mpr p.2⟩ :
        ↥(zeroLossSet X y 2)) := (continuous_swapNeurons.comp continuous_subtype_val).subtype_mk _
  ⟨⟨_, _, fun p ↦ Subtype.ext (swapNeurons_swapNeurons p.1),
    fun p ↦ Subtype.ext (swapNeurons_swapNeurons p.1)⟩, hg, hg⟩
/-- Involution induced on `ConnectedComponents (zeroLossSet X y 2)` by `swapNeurons`. -/
noncomputable def swapConnectedComponents {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    (y : ιN → ℝ) :
    ConnectedComponents ↥(zeroLossSet X y 2) ≃ ConnectedComponents ↥(zeroLossSet X y 2) :=
  let e := swapZeroLossHomeomorph X y
  let f : ConnectedComponents ↥(zeroLossSet X y 2) → ConnectedComponents ↥(zeroLossSet X y 2) :=
    Quotient.lift (fun p ↦ ConnectedComponents.mk (e p)) fun p q h ↦
      ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq
        (e.continuous.image_connectedComponent_subset p ⟨q, h ▸ mem_connectedComponent, rfl⟩))
  have hinv : ∀ c, f (f c) = c :=
    fun c ↦ Quotient.inductionOn c fun p ↦ congrArg ConnectedComponents.mk (e.left_inv p)
  ⟨f, f, hinv, hinv⟩
/-- Equivalence relation identifying connected components swapped by `swapNeurons`. -/
def swapComponentSetoid {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) :
    Setoid (ConnectedComponents ↥(zeroLossSet X y 2)) where
  r c₁ c₂ := c₁ = c₂ ∨ swapConnectedComponents X y c₁ = c₂
  iseqv := have hi := (swapConnectedComponents X y).left_inv
    ⟨fun _ ↦ .inl rfl, fun h ↦ h.elim (fun e ↦ .inl e.symm) fun e ↦ .inr (e ▸ hi _),
      fun h1 h2 ↦ h1.elim (· ▸ h2) fun e1 ↦
        h2.elim (fun e2 ↦ .inr (e2 ▸ e1)) fun e2 ↦ .inl (by rw [← e2, ← e1]; exact (hi _).symm)⟩
theorem zeroLossSet_stackNeg_eq_iUnion {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsUnit A.det) (y : Fin d ⊕ Fin d → ℝ) (hy : ∀ k, 0 < y k) :
    zeroLossSet (stackNeg A) y 2 = ⋃ σ : Fin d → Bool, compSet A y σ := by
  have hmul_inv : ∀ v : Fin d → ℝ, A *ᵥ (A⁻¹ *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  ext ⟨W, α⟩; constructor
  · intro hp
    have hsol : ∀ {u v a b c₁ c₂ : ℝ}, 0 < a → 0 < b → u < 0 → 0 < v → (-u) * c₁ = b →
        v * c₂ = a → 0 < c₁ ∧ 0 < c₂ ∧ u = c₁⁻¹ * (-b) ∧ v = c₂⁻¹ * a := fun _ _ _ _ _ _ ↦
      ⟨by nlinarith, by nlinarith, (eq_inv_mul_iff_mul_eq₀ (by nlinarith)).mpr (by linarith),
        (eq_inv_mul_iff_mul_eq₀ (by nlinarith)).mpr (by linarith)⟩
    let σ : Fin d → Bool := fun i ↦ decide (0 < (A *ᵥ weightCol W 0) i)
    have hrow (i : Fin d) : 0 < α 0 ∧ 0 < α 1 ∧ (A *ᵥ weightCol W 0) i = (α 0)⁻¹ *
        signedTarget y σ i ∧ (A *ᵥ weightCol W 1) i = (α 1)⁻¹ *
        signedTarget y (fun k ↦ !σ k) i := by
      have hinl := congrFun (mem_zeroLossSet_iff.mp hp) (Sum.inl i)
      have hinr := congrFun (mem_zeroLossSet_iff.mp hp) (Sum.inr i)
      simp only [twoLayerReLU_eq_sum_col, Fin.sum_univ_two, stackNeg_mulVec_inl,
        stackNeg_mulVec_inr] at hinl hinr
      rcases lt_or_gt_of_ne (prop1_barrier A y hy hp i 0) with hz0 | hz0 <;>
        rcases lt_or_gt_of_ne (prop1_barrier A y hy hp i 1) with hz1 | hz1
      · rw [relu_of_nonpos hz0.le, relu_of_nonpos hz1.le] at hinl; linarith [hy (.inl i)]
      · simp only [σ, relu_of_nonpos hz0.le, relu_of_nonneg hz1.le, relu_of_nonneg
          (neg_pos.mpr hz0).le, relu_of_nonpos (neg_nonpos.mpr hz1.le), signedTarget_def,
          decide_eq_false hz0.not_gt, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hinl hinr ⊢
        exact hsol (hy (.inl i)) (hy (.inr i)) hz0 hz1 (by linarith) (by linarith)
      · simp only [σ, relu_of_nonneg hz0.le, relu_of_nonpos hz1.le, relu_of_nonpos
          (neg_nonpos.mpr hz0.le), relu_of_nonneg (neg_pos.mpr hz1).le, signedTarget_def,
          decide_eq_true hz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hinl hinr ⊢
        have h := hsol (c₁ := α 1) (c₂ := α 0) (hy (.inl i)) (hy (.inr i)) hz1 hz0
          (by linarith) (by linarith); exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
      · rw [relu_of_nonpos (neg_nonpos.mpr hz0.le), relu_of_nonpos (neg_nonpos.mpr hz1.le)] at hinr
        linarith [hy (.inr i)]
    have hinv_col j (c : ℝ) v (hv : ∀ i, (A *ᵥ weightCol W j) i = c * v i) :
        weightCol W j = c • (A⁻¹ *ᵥ v) := by
      rw [← Matrix.one_mulVec (weightCol W j), ← Matrix.nonsing_inv_mul A hA,
        ← Matrix.mulVec_mulVec, (funext hv : A *ᵥ weightCol W j = c • v), Matrix.mulVec_smul]
    exact mem_iUnion.mpr ⟨σ, (hrow 0).1, (hrow 0).2.1,
      hinv_col 0 _ _ fun i ↦ (hrow i).2.2.1, hinv_col 1 _ _ fun i ↦ (hrow i).2.2.2⟩
  · intro hp; rcases mem_iUnion.mp hp with ⟨σ, h0, h1, hw0, hw1⟩; rw [mem_zeroLossSet_iff]
    have rp {c z : ℝ} (hc : 0 < c) (_ : 0 < z) : relu (c⁻¹ * z) * c = z := by
      rw [relu_of_nonneg (by positivity), mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
    have rn {c z : ℝ} (_ : 0 < c) (_ : 0 < z) : relu (-(c⁻¹ * z)) * c = 0 := by
      rw [relu_of_nonpos (neg_nonpos.mpr (by positivity)), zero_mul]
    ext k; rcases k with i | i <;> rcases hσ : σ i with _ | _ <;>
      simp only [twoLayerReLU_eq_sum_col, Fin.sum_univ_two, stackNeg_mulVec_inl,
        stackNeg_mulVec_inr, hw0, hw1, Matrix.mulVec_smul, hmul_inv, Pi.smul_apply, smul_eq_mul,
        signedTarget_def, hσ, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        mul_neg, neg_neg, rn h0 (hy _), rp h1 (hy _), rp h0 (hy _), rn h1 (hy _), zero_add,
        add_zero]
theorem compSet_pairwise_disjoint {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsUnit A.det) (y : Fin d ⊕ Fin d → ℝ) (hy : ∀ k, 0 < y k) :
    Pairwise (Disjoint on compSet A y) := fun σ τ hne ↦ Set.disjoint_left.mpr fun p hσ hτ ↦
  hne <| funext fun i ↦ by
    have hmul {γ} (hγ : p ∈ compSet A y γ) : A *ᵥ weightCol p.1 0 = (p.2 0)⁻¹ • signedTarget y γ :=
      by rw [hγ.2.2.1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA,
        Matrix.one_mulVec]
    have heq : signedTarget y σ i = signedTarget y τ i := mul_left_cancel₀ (inv_ne_zero hσ.1.ne')
      (by simpa [hmul hσ] using congrFun (hmul hτ) i)
    rcases h1 : σ i with _ | _ <;> rcases h2 : τ i with _ | _ <;>
      simp only [signedTarget_def, h1, h2, Bool.false_eq_true, ↓reduceIte] at heq ⊢ <;>
      linarith [hy (Sum.inl i), hy (Sum.inr i)]
theorem isPathConnected_compSet {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin d ⊕ Fin d → ℝ) (σ : Fin d → Bool) : IsPathConnected (compSet A y σ) := by
  let S : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  let φ (a : ℝ × ℝ) : Matrix (Fin d) (Fin 2) ℝ × (Fin 2 → ℝ) := (Matrix.of fun i j ↦
    if j = 0 then a.1⁻¹ * (A⁻¹ *ᵥ signedTarget y σ) i
    else a.2⁻¹ * (A⁻¹ *ᵥ signedTarget y (fun k ↦ !σ k)) i, fun j ↦ if j = 0 then a.1 else a.2)
  have hcont : ContinuousOn φ S := (continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun j ↦ by
    by_cases hj : j = 0 <;> simp only [Matrix.of_apply, hj, ↓reduceIte]
    · exact (continuousOn_fst.inv₀ (s := S) fun _ h ↦ h.1.ne').mul continuousOn_const
    · exact (continuousOn_snd.inv₀ (s := S) fun _ h ↦ h.2.ne').mul continuousOn_const).prodMk
    (continuousOn_pi.mpr fun j ↦ by by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte] <;>
      [exact continuousOn_fst; exact continuousOn_snd])
  have him : φ '' S = compSet A y σ := Set.ext fun ⟨W, α⟩ ↦ ⟨fun ⟨⟨_, _⟩, ⟨h₁, h₂⟩, hφ⟩ ↦ by
    cases hφ; exact ⟨h₁, h₂, by ext; simp, by ext; simp⟩, fun ⟨h0, h1, hw0, hw1⟩ ↦ ⟨(α 0, α 1),
    ⟨h0, h1⟩, Prod.ext (Matrix.ext fun i j ↦ by fin_cases j <;>
      [simpa [φ] using (congrFun hw0 i).symm; simpa [φ] using (congrFun hw1 i).symm])
      (funext fun j ↦ by fin_cases j <;> rfl)⟩⟩
  exact him ▸ (((convex_Ioi (0 : ℝ)).prod (convex_Ioi 0)).isPathConnected
    ⟨(1, 1), Set.mk_mem_prod one_pos one_pos⟩).image' hcont
/-- Full characterization of the connected components of `zeroLossSet (stackNeg A) y 2` for
invertible `A` and strictly positive `y`, establishing counts `2 ^ d` (ordered) and `2 ^ (d - 1)`
(modulo hidden-neuron swap). -/
theorem appxp2_connectedComponentChar {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsUnit A.det) (y : Fin d ⊕ Fin d → ℝ) (hy : ∀ k, 0 < y k) :
    zeroLossSet (stackNeg A) y 2 = (⋃ σ : Fin d → Bool, compSet A y σ) ∧
    Pairwise (Disjoint on compSet A y) ∧
    (∀ σ, IsPathConnected (compSet A y σ) ∧
      ∀ p ∈ compSet A y σ, compSet A y σ = connectedComponentIn (zeroLossSet (stackNeg A) y 2) p) ∧
    Nat.card (ConnectedComponents ↥(zeroLossSet (stackNeg A) y 2)) = 2 ^ d ∧
    Nat.card (Quotient (swapComponentSetoid (stackNeg A) y)) = 2 ^ (d - 1) := by
  let O := zeroLossSet (stackNeg A) y 2; have hunion := zeroLossSet_stackNeg_eq_iUnion A hA y hy
  have hdisj := compSet_pairwise_disjoint A hA y hy
  have hsub_O : ∀ σ, compSet A y σ ⊆ O := fun σ _ hp ↦ hunion.symm.subset (mem_iUnion.mpr ⟨σ, hp⟩)
  let C : (Fin d → Bool) → Set ↥O := fun τ ↦ Subtype.val ⁻¹' compSet A y τ
  have hpos (γ : Fin d → Bool) {p : Matrix (Fin d) (Fin 2) ℝ × (Fin 2 → ℝ)}
      (hp : p ∈ compSet A y γ) (i : Fin d) :
      if γ i then 0 < (A *ᵥ weightCol p.1 0) i else (A *ᵥ weightCol p.1 0) i < 0 := by
    rw [hp.2.2.1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    rcases hγ : γ i with _ | _ <;> simp only [signedTarget_def, hγ, Bool.false_eq_true,
      ↓reduceIte] <;> [exact mul_neg_of_pos_of_neg (inv_pos.mpr hp.1) (neg_neg_of_pos (hy _));
       exact mul_pos (inv_pos.mpr hp.1) (hy _)]
  have hU_open (τ : Fin d → Bool) : IsOpen (C τ) := by
    have heq : C τ = ⋂ i : Fin d, { p : ↥O |
        if τ i then 0 < (A *ᵥ weightCol p.1.1 0) i else (A *ᵥ weightCol p.1.1 0) i < 0 } := by
      ext ⟨p, hpO⟩; simp only [C, mem_preimage, mem_iInter, mem_ofPred_eq]
      refine ⟨fun hp ↦ hpos τ hp, fun hpU ↦ ?_⟩
      rcases mem_iUnion.mp (hunion.subset hpO) with ⟨τ', hpτ'⟩; suffices τ' = τ by rwa [← this]
      ext i; have h1 := hpos τ' hpτ' i; have h2 := hpU i
      rcases hτ' : τ' i with _ | _ <;> rcases hτ : τ i with _ | _ <;> simp_all <;> linarith
    rw [heq]; refine isOpen_iInter_of_finite fun i ↦ ?_
    have hc : Continuous fun p : ↥O ↦ (A *ᵥ weightCol p.1.1 0) i := by
      simp only [Matrix.mulVec, dotProduct, weightCol_apply]; fun_prop
    split_ifs <;> [exact isOpen_lt continuous_const hc; exact isOpen_lt hc continuous_const]
  have hU_clopen (σ : Fin d → Bool) : IsClopen (C σ) := ⟨isOpen_compl_iff.mp <| by
    rw [show (C σ)ᶜ = ⋃ τ ∈ { τ : Fin d → Bool | τ ≠ σ }, C τ by
      ext ⟨p, hpO⟩; rcases mem_iUnion.mp (hunion.subset hpO) with ⟨τ, hpτ⟩
      exact ⟨fun hp ↦ mem_biUnion (fun h ↦ hp (h ▸ hpτ)) hpτ, fun h hσ ↦
        let ⟨_, hne, hτ⟩ := mem_iUnion₂.mp h; Set.disjoint_left.mp (hdisj hne) hτ hσ⟩]
    exact isOpen_biUnion fun τ _ ↦ hU_open τ, hU_open σ⟩
  have hU_conn σ := ((isPathConnected_compSet A y σ).preimage_coe (hsub_O σ)).isConnected
  have hU_disj : Pairwise (Disjoint on C) := fun _ _ hne ↦ (hdisj hne).preimage Subtype.val
  have hU_union : (⋃ σ, C σ) = Set.univ := by
    ext ⟨_, hpO⟩; simpa [C, mem_iUnion] using mem_iUnion.mp (hunion.subset hpO)
  let equivCC := ConnectedComponents.equivOfIsClopenOfIsConnected hU_clopen hU_disj hU_union hU_conn
  have hequiv_swap c : equivCC (swapConnectedComponents (stackNeg A) y c) =
      fun k ↦ !(equivCC c) k := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨τ, hτ⟩ := mem_iUnion.mp (hunion.subset p.2)
    have hmk q {γ} (hq : q ∈ C γ) :=
      ConnectedComponents.equivOfIsClopenOfIsConnected_mk hU_clopen hU_disj hU_union hU_conn q hq
    rw [hmk p hτ]; refine hmk ⟨swapNeurons p.1, _⟩ ⟨hτ.2.1, hτ.1, rfl.trans hτ.2.2.2, ?_⟩
    rw [show (fun i ↦ !(!(τ i))) = τ from funext fun i ↦ Bool.not_not _]; exact rfl.trans hτ.2.2.1
  let qFun (σ : Fin d → Bool) (i : { i : Fin d // i ≠ 0 }) := if σ 0 then σ i.1 else !σ i.1
  let qEquiv : Quotient (swapComponentSetoid (stackNeg A) y) ≃ ({ i : Fin d // i ≠ 0 } → Bool) :=
    { toFun := Quotient.lift (fun c ↦ qFun (equivCC c)) fun a b h ↦ h.elim (fun e ↦ e ▸ rfl)
        fun hab ↦ by rw [← hab, hequiv_swap]; ext i; rcases h0 : equivCC a 0 with _ | _ <;>
          simp [qFun, h0]
      invFun := fun f ↦ Quotient.mk _ (equivCC.symm fun i ↦ if h : i = 0 then true else f ⟨i, h⟩)
      left_inv := fun q ↦ Quotient.inductionOn q fun c ↦ Quotient.sound <| by
        rcases h0 : equivCC c 0 with _ | _
        · right; exact equivCC.injective (by
            rw [hequiv_swap]; ext i; by_cases hi : i = 0 <;> simp [qFun, hi, h0])
        · left; exact equivCC.injective (funext fun i ↦ by
            by_cases hi : i = 0 <;> simp [qFun, hi, h0])
      right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by simp [qFun, hi] }
  refine ⟨hunion, hdisj, fun σ ↦ ⟨isPathConnected_compSet A y σ, fun p hp ↦ ?_⟩, ?_, ?_⟩
  · have hpre_cc : C σ = connectedComponent ⟨p, hsub_O σ hp⟩ := Subset.antisymm
      ((hU_conn σ).isPreconnected.subset_connectedComponent hp)
      ((hU_clopen σ).connectedComponent_subset hp)
    rw [connectedComponentIn_eq_image (hsub_O σ hp), ← hpre_cc, Subtype.image_preimage_coe,
      inter_eq_right.mpr (hsub_O σ)]
  · rw [Nat.card_congr equivCC, Nat.card_eq_fintype_card]; simp
  · classical
    rw [Nat.card_congr qEquiv, Nat.card_eq_fintype_card]; simp [Fintype.card_subtype_compl]
end FiniteWidthComponents
/-! ### 3. Component-Wise Norm Infima on `C(p, q)` -/
section CompPairInfima
/-- Two-column parameterized solution family `C(p, q)` with columns `p / α₁`, `q / α₂`. -/
def compPairSet {d : ℕ} (p q : Fin d → ℝ) : Set (Matrix (Fin d) (Fin 2) ℝ × (Fin 2 → ℝ)) :=
  { x | 0 < x.2 0 ∧ 0 < x.2 1 ∧ weightCol x.1 0 = (x.2 0)⁻¹ • p ∧ weightCol x.1 1 = (x.2 1)⁻¹ • q }
theorem compPairSet_def {d : ℕ} (p q : Fin d → ℝ) : compPairSet p q = { x | 0 < x.2 0 ∧
    0 < x.2 1 ∧ weightCol x.1 0 = (x.2 0)⁻¹ • p ∧ weightCol x.1 1 = (x.2 1)⁻¹ • q } := rfl
@[simp, grind =] theorem mem_compPairSet_iff {d : ℕ} {p q : Fin d → ℝ}
    {x : Matrix (Fin d) (Fin 2) ℝ × (Fin 2 → ℝ)} : x ∈ compPairSet p q ↔ 0 < x.2 0 ∧ 0 < x.2 1 ∧
      weightCol x.1 0 = (x.2 0)⁻¹ • p ∧ weightCol x.1 1 = (x.2 1)⁻¹ • q := Iff.rfl
theorem compSet_eq_compPairSet {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (y : Fin d ⊕ Fin d → ℝ)
    (σ : Fin d → Bool) : compSet A y σ = compPairSet (A⁻¹ *ᵥ signedTarget y σ)
      (A⁻¹ *ᵥ signedTarget y (fun i ↦ !σ i)) := rfl
private lemma compPairSet_nonempty {d : ℕ} (p q : Fin d → ℝ) : (compPairSet p q).Nonempty :=
  ⟨(Matrix.of fun i (j : Fin 2) ↦ if j = 0 then p i else q i, fun _ ↦ 1),
    one_pos, one_pos, by ext; simp, by ext; simp⟩
/-- Closed form for `R_∞(C(p, q)) = sqrt (max ‖p‖_∞ ‖q‖_∞)`. -/
theorem regInf_compPair {d : ℕ} (p q : Fin d → ℝ) :
    sInf (maxRegNorm '' compPairSet p q) = Real.sqrt (max (vecInfNorm p) (vecInfNorm q)) := by
  let M := max (vecInfNorm p) (vecInfNorm q)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf ((compPairSet_nonempty p q).image maxRegNorm) ?_)
  · let t := Real.sqrt M + ε; have ht : 0 < t := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
    let W : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then t⁻¹ * p i else t⁻¹ * q i
    have hM_le : M ≤ t ^ 2 := (Real.sq_sqrt (le_max_of_le_left (vecInfNorm_nonneg p))).symm.trans_le
      (sq_le_sq' (by linarith [Real.sqrt_nonneg M]) (le_add_of_nonneg_right hε.le))
    have hcol (v : Fin d → ℝ) i (hv : vecInfNorm v ≤ M) : t⁻¹ * |v i| ≤ t :=
      (mul_le_mul_of_nonneg_left ((abs_apply_le_vecInfNorm v i).trans (hv.trans hM_le))
        (inv_nonneg.mpr ht.le)).trans_eq (by field_simp)
    refine le_trans (csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact maxRegNorm_nonneg x⟩
      ⟨(W, fun _ ↦ t), ⟨ht, ht, by ext; simp [W], by ext; simp [W]⟩, rfl⟩) ?_
    rw [maxRegNorm_apply]; exact max_le ((matMaxNorm_le_iff ht.le).mpr fun i j ↦ by
        dsimp [W]; split_ifs <;> simp only [abs_mul, abs_of_pos (inv_pos.mpr ht)] <;>
          [exact hcol p i (le_max_left _ _); exact hcol q i (le_max_right _ _)])
      ((vecInfNorm_le_iff ht.le).mpr fun _ ↦ by simp [abs_of_pos ht])
  · rintro _ ⟨⟨W, α⟩, ⟨h0, h1, hw0, hw1⟩, rfl⟩
    have hcol {j : Fin 2} {v : Fin d → ℝ} (hj : 0 < α j) (hw : weightCol W j = (α j)⁻¹ • v) :
        vecInfNorm v ≤ maxRegNorm (W, α) ^ 2 := by
      have hw' : (α j)⁻¹ * vecInfNorm v ≤ maxRegNorm (W, α) := by
        rw [← abs_of_pos (inv_pos.mpr hj), ← vecInfNorm_smul, ← hw]
        exact ((vecInfNorm_le_iff (matMaxNorm_nonneg W)).2 fun i ↦
          abs_apply_le_matMaxNorm W i j).trans (le_max_left _ _)
      rw [sq, show vecInfNorm v = α j * ((α j)⁻¹ * vecInfNorm v) by field_simp]
      exact mul_le_mul ((abs_of_pos hj ▸ abs_apply_le_vecInfNorm α j).trans (le_max_right _ _))
        hw' (mul_nonneg (inv_nonneg.mpr hj.le) (vecInfNorm_nonneg v)) (maxRegNorm_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨maxRegNorm_nonneg _, max_le (hcol h0 hw0) (hcol h1 hw1)⟩
private lemma dotProduct_sq_le {d : ℕ} (u v : Fin d → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ vecTwoNorm u ^ 2 * vecTwoNorm v ^ 2 := by
  rw [vecTwoNorm_sq_eq_sum, vecTwoNorm_sq_eq_sum]; exact Finset.sum_mul_sq_le_sq_mul_sq _ u v
private lemma vecTwoNorm_smul_add_smul_sq {d : ℕ} (u v : Fin d → ℝ) (s t : ℝ) :
    vecTwoNorm (s • u + t • v) ^ 2 =
      s ^ 2 * vecTwoNorm u ^ 2 + t ^ 2 * vecTwoNorm v ^ 2 + 2 * s * t * (u ⬝ᵥ v) := by
  simp only [vecTwoNorm_sq_eq_sum, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sq,
    mul_pow, Finset.sum_add_distrib]
  simp_rw [show ∀ i, 2 * (s * u i) * (t * v i) = 2 * s * t * (u i * v i) from fun _ ↦ by ring,
    ← Finset.mul_sum]; ring
private lemma vecTwoNorm_W_transpose_mulVec_sq {d : ℕ} {W : Matrix (Fin d) (Fin 2) ℝ}
    {α : Fin 2 → ℝ} {p q : Fin d → ℝ} (hw0 : weightCol W 0 = (α 0)⁻¹ • p)
    (hw1 : weightCol W 1 = (α 1)⁻¹ • q) (x : Fin d → ℝ) :
    vecTwoNorm (Wᵀ *ᵥ x) ^ 2 = (p ⬝ᵥ x) ^ 2 / α 0 ^ 2 + (q ⬝ᵥ x) ^ 2 / α 1 ^ 2 := by
  have hcol j v (hw : weightCol W j = (α j)⁻¹ • v) : (Wᵀ *ᵥ x) j = (α j)⁻¹ * (v ⬝ᵥ x) := by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← weightCol_apply W j i, hw, Pi.smul_apply, smul_eq_mul]; ring
  rw [vecTwoNorm_sq_eq_sum, Fin.sum_univ_two, hcol 0 p hw0, hcol 1 q hw1]; ring
/-- Closed form for `R_op(C(p, q)) = (‖p‖_2^2 + ‖q‖_2^2 + 2 |p ⬝ᵥ q|)^(1/4)`. -/
theorem regOp_compPair {d : ℕ} (p q : Fin d → ℝ) :
    sInf (opRegNorm '' compPairSet p q) =
      (vecTwoNorm p ^ 2 + vecTwoNorm q ^ 2 + 2 * |p ⬝ᵥ q|) ^ (1 / 4 : ℝ) := by
  let a := vecTwoNorm p ^ 2; let b := vecTwoNorm q ^ 2; let c := p ⬝ᵥ q
  let A := a + |c|; let B := b + |c|; let K := a + b + 2 * |c|; let L := K ^ (1 / 4 : ℝ)
  let τ : ℝ := if 0 ≤ c then 1 else -1; have hK : 0 ≤ K := by positivity
  have hL4 : L ^ 4 = K := by rw [← Real.rpow_natCast L 4, ← Real.rpow_mul hK]; norm_num
  have hτ2 : τ ^ 2 = 1 := by simp only [τ]; split_ifs <;> norm_num
  have hτc : τ * c = |c| := by simp only [τ]; split_ifs with hc <;>
    [rw [one_mul, abs_of_nonneg hc]; rw [neg_one_mul, abs_of_neg (lt_of_not_ge hc)]]
  have hds (v : Fin d → ℝ) : v ⬝ᵥ v = vecTwoNorm v ^ 2 := by
    rw [vecTwoNorm_sq_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  let w₁ := (1 : ℝ) • p + τ • q; have hw₁ : vecTwoNorm w₁ ^ 2 = K := by
    rw [vecTwoNorm_smul_add_smul_sq, one_pow, one_mul, hτ2, one_mul, mul_one]
    dsimp only [a, b, c, K]; linarith [hτc]
  have hbessel : ∀ x : Fin d → ℝ,
      B * (p ⬝ᵥ x) ^ 2 + A * (q ⬝ᵥ x) ^ 2 ≤ A * B * vecTwoNorm x ^ 2 := fun x ↦ by
    by_cases hK0 : K = 0
    · rw [show A = 0 by dsimp [K, a, b] at hK0; nlinarith [abs_nonneg c],
        show B = 0 by dsimp [K, a, b] at hK0; nlinarith [abs_nonneg c]]; simp
    · have hKp : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
      let w₂ := B • p + (-(τ * A)) • q; let z := K • x + (-(w₁ ⬝ᵥ x)) • w₁
      have horth : w₁ ⬝ᵥ w₂ = 0 := by
        simp only [w₁, w₂, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hds, dotProduct_comm q p]; linear_combination (B - A) * hτc - A * b * hτ2
      have hw₂ : vecTwoNorm w₂ ^ 2 ≤ A * B * K := by
        rw [vecTwoNorm_smul_add_smul_sq, show B ^ 2 * a + (-(τ * A)) ^ 2 * b +
          2 * B * (-(τ * A)) * c = A * B * K - |c| * K ^ 2 + A ^ 2 * b * (τ ^ 2 - 1) -
            2 * A * B * (τ * c - |c|) by dsimp [A, B, K]; ring, hτ2, hτc]
        nlinarith [abs_nonneg c, sq_nonneg K]
      have hq : A * B * (w₁ ⬝ᵥ x) ^ 2 + (w₂ ⬝ᵥ x) ^ 2 ≤ A * B * K * vecTwoNorm x ^ 2 := by
        have hcs := (dotProduct_sq_le w₂ z).trans (mul_le_mul_of_nonneg_right hw₂ (sq_nonneg _))
        rw [show w₂ ⬝ᵥ z = K * (w₂ ⬝ᵥ x) by simp only [z, dotProduct_add, dotProduct_smul,
          smul_eq_mul, dotProduct_comm w₂ w₁, horth, mul_zero, add_zero],
          vecTwoNorm_smul_add_smul_sq, hw₁, dotProduct_comm x w₁, mul_pow] at hcs
        exact le_of_mul_le_mul_left (sub_nonneg.mp <| (sub_nonneg.mpr hcs).trans_eq (by ring))
          (sq_pos_of_pos hKp)
      refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (hq.trans_eq (by ring))) hKp
      simp only [w₁, w₂, add_dotProduct, smul_dotProduct, smul_eq_mul]
      dsimp only [A, B, K]; linear_combination -(A * B + A ^ 2) * (q ⬝ᵥ x) ^ 2 * hτ2
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf ((compPairSet_nonempty p q).image opRegNorm) ?_)
  · let L' := L + ε; let δ := (L' ^ 4 - K) / 2; let A' := A + δ; let B' := B + δ; let sK := L' ^ 2
    have hδ : 0 < δ := half_pos <| sub_pos.mpr <|
      hL4 ▸ pow_lt_pow_left₀ (lt_add_of_pos_right L hε) (Real.rpow_nonneg hK _) (by norm_num)
    have hpos : 0 < A' ∧ 0 < B' ∧ 0 < sK := ⟨by positivity, by positivity, by positivity⟩
    let α : Fin 2 → ℝ := fun j ↦ if j = 0 then Real.sqrt (A' / sK) else Real.sqrt (B' / sK)
    let W : Matrix (Fin d) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then (α 0)⁻¹ * p i else (α 1)⁻¹ * q i
    have hα_sq : α 0 ^ 2 = A' / sK ∧ α 1 ^ 2 = B' / sK := ⟨by simp [α, Real.sq_sqrt
      (div_pos hpos.1 hpos.2.2).le], by simp [α, Real.sq_sqrt (div_pos hpos.2.1 hpos.2.2).le]⟩
    have hw0 : weightCol W 0 = (α 0)⁻¹ • p := by ext; simp [W]
    have hw1 : weightCol W 1 = (α 1)⁻¹ • q := by ext; simp [W]
    have hαn : vecTwoNorm α = L' := (sq_eq_sq₀ (vecTwoNorm_nonneg α) (by positivity)).mp <| by
      rw [vecTwoNorm_sq_eq_sum, Fin.sum_univ_two, hα_sq.1, hα_sq.2, ← add_div, show A' + B' =
        sK ^ 2 by dsimp [A', B', A, B, δ, K, sK, L']; ring, div_eq_iff hpos.2.2.ne', sq]
    have hW : matOpNorm W ≤ L' := by
      rw [← matOpNorm_transpose]; refine matOpNorm_le_of_mulVec_bound (by positivity) fun x ↦
        le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) (vecTwoNorm_nonneg x)) ?_
      rw [vecTwoNorm_W_transpose_mulVec_sq hw0 hw1 x, mul_pow, hα_sq.1, hα_sq.2]
      have hnum : B' * (p ⬝ᵥ x) ^ 2 + A' * (q ⬝ᵥ x) ^ 2 ≤ A' * B' * vecTwoNorm x ^ 2 := by
        have h1 := hbessel x; have h2 := mul_nonneg hδ.le (sub_nonneg.mpr (dotProduct_sq_le p x))
        have h3 := mul_nonneg hδ.le (sub_nonneg.mpr (dotProduct_sq_le q x))
        have h4 : 0 ≤ (2 * δ * |c| + δ ^ 2) * vecTwoNorm x ^ 2 := by positivity
        dsimp only [A', B', A, B, a, b, c] at h1 h4 ⊢; linarith
      rw [div_div_eq_mul_div, div_div_eq_mul_div, show (p ⬝ᵥ x) ^ 2 * sK / A' +
          (q ⬝ᵥ x) ^ 2 * sK / B' = sK * (B' * (p ⬝ᵥ x) ^ 2 + A' * (q ⬝ᵥ x) ^ 2) / (A' * B') by
          field_simp [hpos.1.ne', hpos.2.1.ne'], div_le_iff₀ (mul_pos hpos.1 hpos.2.1)]
      exact (mul_le_mul_of_nonneg_left hnum hpos.2.2.le).trans_eq (by ring)
    refine le_trans (csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact opRegNorm_nonneg x⟩ ⟨(W, α),
      ⟨by dsimp [α]; positivity, by dsimp [α]; positivity, hw0, hw1⟩, rfl⟩) ?_
    rw [opRegNorm_apply]; exact max_le hW hαn.le
  · rintro _ ⟨⟨W, α⟩, ⟨h0, h1, hw0, hw1⟩, rfl⟩
    by_cases hK0 : K = 0
    · change K ^ (1 / 4 : ℝ) ≤ _; rw [hK0, Real.zero_rpow (by norm_num)]; exact opRegNorm_nonneg _
    · have hKp : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
      have hpx : p ⬝ᵥ w₁ = A := by
        dsimp only [w₁, A]; rw [dotProduct_add, one_smul, dotProduct_smul, smul_eq_mul, hds, hτc]
      have hqx : (q ⬝ᵥ w₁) ^ 2 = B ^ 2 := by
        rw [show (q ⬝ᵥ w₁) ^ 2 = (τ * (q ⬝ᵥ w₁)) ^ 2 by rw [mul_pow, hτ2, one_mul]]; congr 1
        simp only [w₁, one_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
          dotProduct_comm q p, hds]; dsimp only [B, b, c]; linear_combination b * hτ2 + hτc
      have hWm : vecTwoNorm (Wᵀ *ᵥ w₁) ^ 2 ≤ matOpNorm W ^ 2 * K := by
        simpa [mul_pow, hw₁, matOpNorm_transpose] using
          pow_le_pow_left₀ (vecTwoNorm_nonneg _) (matOpNorm_mulVec_le Wᵀ w₁) 2
      have hdiff : (α 0 ^ 2 + α 1 ^ 2) * (A ^ 2 / α 0 ^ 2 + B ^ 2 / α 1 ^ 2) - K ^ 2 =
          (A * (α 1 / α 0) - B * (α 0 / α 1)) ^ 2 := by dsimp [K, A, B]; field_simp; ring
      have hcs : K ^ 2 ≤ vecTwoNorm α ^ 2 * (matOpNorm W ^ 2 * K) := by
        rw [vecTwoNorm_sq_eq_sum, Fin.sum_univ_two]
        exact (show K ^ 2 ≤ (α 0 ^ 2 + α 1 ^ 2) * vecTwoNorm (Wᵀ *ᵥ w₁) ^ 2 by
          rw [vecTwoNorm_W_transpose_mulVec_sq hw0 hw1 w₁, hpx, hqx]
          linarith [sq_nonneg (A * (α 1 / α 0) - B * (α 0 / α 1))]).trans
            (mul_le_mul_of_nonneg_left hWm (by positivity))
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (opRegNorm_nonneg _) ?_
      rw [hL4, opRegNorm_apply]
      exact (le_of_mul_le_mul_right (by rw [← sq, mul_assoc]; exact hcs) hKp).trans
        ((mul_le_mul (pow_le_pow_left₀ (vecTwoNorm_nonneg _) (le_max_right _ _) 2)
          (pow_le_pow_left₀ (matOpNorm_nonneg _) (le_max_left _ _) 2) (sq_nonneg _)
          (sq_nonneg _)).trans_eq (by ring))
/-- Equivalent max-norm form `R_op(C(p, q)) = sqrt (max ‖p + q‖_2 ‖p - q‖_2)`. -/
theorem regOp_compPair_eq_max_norm {d : ℕ} (p q : Fin d → ℝ) :
    sInf (opRegNorm '' compPairSet p q) =
      Real.sqrt (max (vecTwoNorm (p + q)) (vecTwoNorm (p - q))) := by
  rw [regOp_compPair]; have hadd := vecTwoNorm_smul_add_smul_sq p q 1 1
  have hsub := vecTwoNorm_smul_add_smul_sq p q 1 (-1)
  simp only [one_smul, one_pow, one_mul, mul_one, neg_one_smul, neg_sq, mul_neg] at hadd hsub
  rw [← sub_eq_add_neg] at hsub; have hmax_sq : max (vecTwoNorm (p + q)) (vecTwoNorm (p - q)) ^ 2 =
      vecTwoNorm p ^ 2 + vecTwoNorm q ^ 2 + 2 * |p ⬝ᵥ q| := by
    rcases le_or_gt 0 (p ⬝ᵥ q) with hc | hc
    · rw [max_eq_left (le_of_pow_le_pow_left₀ two_ne_zero (vecTwoNorm_nonneg _) (by linarith)),
        hadd, abs_of_nonneg hc]
    · rw [max_eq_right (le_of_pow_le_pow_left₀ two_ne_zero (vecTwoNorm_nonneg _) (by linarith)),
        hsub, abs_of_neg hc]; ring
  rw [← Real.sqrt_sq (le_max_of_le_left (vecTwoNorm_nonneg _)), hmax_sq, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
end CompPairInfima
end Papers.arxiv_2605_09991
