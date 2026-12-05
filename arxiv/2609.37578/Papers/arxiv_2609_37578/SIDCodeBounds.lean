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

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparseIndep
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2609_37578.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translocation Paths and SID Deletion-Correcting Code Lower Bounds

Formalizes the shared cyclic-shift primitives, the locally-sparse asymptotic independence-number
reduction, and the SID lower bound part of Theorem `thm:prelim-bounds` from Section 2.3 of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- `insertShift`, `exists_insertShift_gap`, `abs_sub_orderEmbOfFin_le`, `choose_le_pow`,
  `card_cliqueFinset_three_le_sum_ordered`: shared combinatorial shift, rank-displacement, and
  triangle-counting helpers reused across both SID and PID analyses.
- `indepNum_lower_asymptotic_of_degree_triangle_bounds`: unified greedy / Bollobás locally-sparse
  asymptotic lower bound $\Omega(\frac{m! \log_2 m}{m^a})$ from degree $O(m^a)$ and triangle count
  $O(m! m^b)$ whenever $b < 2a$.
- `onePointTransloc`, `applyTranslocSeq`, `isLeast_translocSeq_length_eq_permUlamDist`:
  one-point translocation characterization of Ulam distance $d_{\mathrm{U}}(\pi, \sigma)$.
- `closeTranslocSeqs`, `card_closeTranslocSeqs_le`: upper bound $O_t(m^{t + h})$ on length-$h$
  close-endpoint translocation sequences for $h \le 2t$.
- `sidConfusabilityGraph_degree_le`, `sidConfusabilityGraph_card_triangles_le`,
  `maxSIDCodeSize_lower_asymptotic`: degree bound $O_t(m^{2t})$, triangle bound
  $O_t(m! m^{3t})$, and lower bound $M_{\mathrm{SID}}(m, t) = \Omega_t(m! \log_2 m / m^{2t})$.

## Source correspondence

- `main_paper/notation.tex` (`thm:prelim-bounds`, SID lower bound) and
  `Appendix/lower_bound.tex` (translocation-path analogue of Appendix A).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37578

/-! ### 1. Cyclic Shifts, Gap Insertion, Core Rank Bounds, and Triangle Sums -/

/-- Cyclic shift permutation on `Fin m` sending `a ↦ b` and preserving the relative order of all
other coordinates (`a.succAbove i ↦ b.succAbove i`). -/
def insertShift : ∀ {m : ℕ}, Fin m → Fin m → Equiv.Perm (Fin m)
  | 0, a, _ => a.elim0
  | _ + 1, a, b => (finSuccEquiv' a).trans (finSuccEquiv' b).symm

@[simp]
lemma insertShift_self {m : ℕ} (a b : Fin m) : insertShift a b a = b := by
  cases m with
  | zero => exact a.elim0
  | succ _ => simp [insertShift]

@[simp]
lemma insertShift_succAbove {n : ℕ} (a b : Fin (n + 1)) (i : Fin n) :
    insertShift a b (a.succAbove i) = b.succAbove i := by
  simp [insertShift]

@[simp]
lemma insertShift_symm {m : ℕ} (a b : Fin m) : (insertShift a b).symm = insertShift b a := by
  cases m with
  | zero => exact a.elim0
  | succ _ => rfl

@[simp]
lemma insertShift_diag {m : ℕ} (a : Fin m) : insertShift a a = 1 := by
  cases m with
  | zero => exact a.elim0
  | succ _ =>
    ext x
    simp [insertShift]

@[simp]
lemma insertShift_apply_inv {m : ℕ} (a b x : Fin m) :
    insertShift b a (insertShift a b x) = x := by
  rw [← insertShift_symm]
  exact (insertShift a b).symm_apply_apply x

/-- `insertShift a b` preserves strict order on coordinates distinct from `a`. -/
lemma insertShift_lt_iff {m : ℕ} {a b x y : Fin m} (hx : x ≠ a) (hy : y ≠ a) :
    insertShift a b x < insertShift a b y ↔ x < y := by
  cases m with
  | zero => exact a.elim0
  | succ _ =>
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
    simp [insertShift_succAbove]

private lemma succAbove_val_cases {n : ℕ} (c : Fin (n + 1)) (i : Fin n) :
    (c.succAbove i).val = i.val ∨ (c.succAbove i).val = i.val + 1 := by
  by_cases h : i.castSucc < c
  · left; rw [Fin.succAbove_of_castSucc_lt c i h]; rfl
  · right; rw [Fin.succAbove_of_le_castSucc c i (le_of_not_gt h)]; rfl

/-- `insertShift a b` changes every coordinate `x ≠ a` by at most `1`. -/
lemma abs_sub_insertShift_le_one {m : ℕ} {a b x : Fin m} (hx : x ≠ a) :
    |((insertShift a b x).val : ℤ) - (x.val : ℤ)| ≤ 1 := by
  cases m with
  | zero => exact a.elim0
  | succ _ =>
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    rw [insertShift_succAbove]
    rcases succAbove_val_cases a i with ha | ha <;>
      rcases succAbove_val_cases b i with hb | hb <;>
      rw [abs_le] <;> constructor <;> omega

/-- Given `u : Fin (n + 1)` and subsets `B, A ⊆ Fin (n + 1) \ {u}` with every element of `B`
strictly smaller than every element of `A`, there exists a gap position `p : Fin (n + 1)` placing
all of `B` below `p` and all of `A` above `p` after `insertShift u p`. -/
lemma exists_insertShift_gap {n : ℕ} (u : Fin (n + 1)) (B A : Finset (Fin (n + 1)))
    (hBu : u ∉ B) (hAu : u ∉ A) (hBA : ∀ b ∈ B, ∀ a ∈ A, b < a) :
    ∃ p : Fin (n + 1), (∀ b ∈ B, insertShift u p b < p) ∧ (∀ a ∈ A, p < insertShift u p a) := by
  let B' : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ u.succAbove i ∈ B
  by_cases hB' : B'.Nonempty
  · let imax : Fin n := B'.max' hB'
    refine ⟨imax.succ, ?_, ?_⟩
    · intro b hb
      have hbu : b ≠ u := fun h ↦ hBu (h ▸ hb)
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hbu
      have hi : i ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩
      have hle : i ≤ imax := Finset.le_max' B' i hi
      have hlt : i.castSucc < imax.succ := by
        rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]
        exact Nat.lt_succ_of_le (Fin.le_def.mp hle)
      rw [insertShift_succAbove, Fin.succAbove_of_castSucc_lt imax.succ i hlt]
      exact hlt
    · intro a ha
      have hau : a ≠ u := fun h ↦ hAu (h ▸ ha)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hau
      have himax : u.succAbove imax ∈ B := (Finset.mem_filter.mp (Finset.max'_mem B' hB')).2
      have hij : imax < j := (Fin.succAbove_lt_succAbove_iff (p := u)).mp (hBA _ himax _ ha)
      have hle : imax.succ ≤ j.castSucc := by
        rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]
        exact Nat.succ_le_of_lt (Fin.lt_def.mp hij)
      rw [insertShift_succAbove, Fin.succAbove_of_le_castSucc imax.succ j hle]
      rw [Fin.lt_def]; simp only [Fin.val_succ]
      exact Nat.lt_succ_of_le (Nat.succ_le_of_lt (Fin.lt_def.mp hij))
  · refine ⟨0, ?_, ?_⟩
    · intro b hb
      have hbu : b ≠ u := fun h ↦ hBu (h ▸ hb)
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hbu
      exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩⟩ hB'
    · intro a ha
      have hau : a ≠ u := fun h ↦ hAu (h ▸ ha)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hau
      rw [insertShift_succAbove, Fin.succAbove_of_le_castSucc 0 j (Fin.zero_le _)]
      exact Fin.succ_pos j

/-- Inside any `(m - t)`-element subset `A ⊆ Fin m` (for `t ≤ m`), the `k`-th smallest element
has value in `[k, k + t]`. -/
lemma orderEmbOfFin_val_bounds {m t : ℕ} (ht : t ≤ m) {A : Finset (Fin m)} (hA : A.card = m - t)
    (k : Fin (m - t)) :
    k.val ≤ (A.orderEmbOfFin hA k).val ∧ (A.orderEmbOfFin hA k).val ≤ k.val + t := by
  let a : Fin m := A.orderEmbOfFin hA k
  have hsub₁ : (Finset.Iio k).image (A.orderEmbOfFin hA) ⊆ Finset.Iio a := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_Iio.mpr ((A.orderEmbOfFin hA).strictMono (Finset.mem_Iio.mp hj))
  have hcard_img : ((Finset.Iio k).image (A.orderEmbOfFin hA)).card = k.val := by
    rw [Finset.card_image_of_injective _ (A.orderEmbOfFin hA).injective, Fin.card_Iio]
  have hlow : k.val ≤ a.val := by
    rw [← hcard_img, ← Fin.card_Iio a]
    exact Finset.card_le_card hsub₁
  have hsub₂ : Finset.Iio a ⊆ (Finset.Iio k).image (A.orderEmbOfFin hA) ∪ Aᶜ := by
    intro b hb
    by_cases hbA : b ∈ A
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
      let j : Fin (m - t) := (A.orderIsoOfFin hA).symm ⟨b, hbA⟩
      have hjb : A.orderEmbOfFin hA j = b := congrArg Subtype.val
        ((A.orderIsoOfFin hA).apply_symm_apply ⟨b, hbA⟩)
      refine ⟨j, Finset.mem_Iio.mpr ?_, hjb⟩
      exact (A.orderEmbOfFin hA).lt_iff_lt.mp (hjb.symm ▸ Finset.mem_Iio.mp hb)
    · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hbA)
  have hAc : Aᶜ.card = t := by
    rw [Finset.card_compl, Fintype.card_fin, hA]; omega
  have hhigh : a.val ≤ k.val + t := by
    calc a.val = (Finset.Iio a).card := (Fin.card_Iio a).symm
      _ ≤ ((Finset.Iio k).image (A.orderEmbOfFin hA) ∪ Aᶜ).card := Finset.card_le_card hsub₂
      _ ≤ ((Finset.Iio k).image (A.orderEmbOfFin hA)).card + Aᶜ.card := Finset.card_union_le _ _
      _ = k.val + t := by rw [hcard_img, hAc]
  exact ⟨hlow, hhigh⟩

/-- Elements of equal rank `k` in two `(m - t)`-element subsets of `Fin m` differ by at most `t`. -/
lemma abs_sub_orderEmbOfFin_le {m t : ℕ} (ht : t ≤ m) {A B : Finset (Fin m)}
    (hA : A.card = m - t) (hB : B.card = m - t) (k : Fin (m - t)) :
    |((A.orderEmbOfFin hA k).val : ℤ) - ((B.orderEmbOfFin hB k).val : ℤ)| ≤ (t : ℤ) := by
  have ha := orderEmbOfFin_val_bounds ht hA k
  have hb := orderEmbOfFin_val_bounds ht hB k
  rw [abs_le]
  constructor <;> omega

/-- Cardinality of the subtype of `ℓ`-element subsets of `Fin h`. -/
lemma card_subtype_card_eq (h ℓ : ℕ) :
    Fintype.card { K : Finset (Fin h) // K.card = ℓ } = h.choose ℓ := by
  have hbij : Fintype.card { K : Finset (Fin h) // K.card = ℓ } =
      (Finset.powersetCard ℓ (Finset.univ : Finset (Fin h))).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨K, hK⟩ ↦ ⟨K, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hK⟩⟩
        invFun := fun ⟨K, hK⟩ ↦ ⟨K, (Finset.mem_powersetCard.mp hK).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Elementary binomial upper bound `m.choose t ≤ m ^ t`. -/
lemma choose_le_pow (m t : ℕ) : m.choose t ≤ m ^ t := by
  classical
  let enc : { S : Finset (Fin m) // S.card = t } → (Fin t → Fin m) :=
    fun S i ↦ S.1.orderEmbOfFin S.2 i
  have hinj : Function.Injective enc := by
    intro S₁ S₂ h
    apply Subtype.ext
    ext x
    constructor <;> intro hx
    · let i := (S₁.1.orderIsoOfFin S₁.2).symm ⟨x, hx⟩
      have hx₁ : enc S₁ i = x := congrArg Subtype.val
        ((S₁.1.orderIsoOfFin S₁.2).apply_symm_apply ⟨x, hx⟩)
      rw [← hx₁, h]
      exact S₂.1.orderEmbOfFin_mem S₂.2 i
    · let i := (S₂.1.orderIsoOfFin S₂.2).symm ⟨x, hx⟩
      have hx₂ : enc S₂ i = x := congrArg Subtype.val
        ((S₂.1.orderIsoOfFin S₂.2).apply_symm_apply ⟨x, hx⟩)
      rw [← hx₂, ← h]
      exact S₁.1.orderEmbOfFin_mem S₁.2 i
  calc m.choose t = Fintype.card { S : Finset (Fin m) // S.card = t } :=
        (card_subtype_card_eq m t).symm
    _ ≤ Fintype.card (Fin t → Fin m) := Fintype.card_le_of_injective enc hinj
    _ = m ^ t := by simp

/-- Bounding unordered triangles of a finite simple graph by ordered triangles summed over roots. -/
lemma card_cliqueFinset_three_le_sum_ordered {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.cliqueFinset 3).card ≤
      ∑ v : V, (Finset.univ.filter fun p : V × V ↦
        G.Adj v p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj v p.2).card := by
  classical
  let Tri := Finset.univ.filter fun q : V × V × V ↦
    G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2 ∧ G.Adj q.1 q.2.2
  have hTri_card : Tri.card =
      ∑ v : V, (Finset.univ.filter fun p : V × V ↦
        G.Adj v p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj v p.2).card := by
    simp only [Tri, Finset.card_filter, Fintype.sum_prod_type]
  rw [← hTri_card]
  have hex : ∀ C ∈ G.cliqueFinset 3,
      ∃ q : V × V × V, q ∈ Tri ∧ C = {q.1, q.2.1, q.2.2} := by
    intro C hC
    rw [SimpleGraph.mem_cliqueFinset_iff] at hC
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hC.card_eq
    refine ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, rfl⟩
    · exact hC.isClique (by simp) (by simp) hab
    · exact hC.isClique (by simp) (by simp) hbc
    · exact hC.isClique (by simp) (by simp) hac
  choose f hfTri hfEq using hex
  rw [← Fintype.card_coe (G.cliqueFinset 3), ← Fintype.card_coe Tri]
  refine Fintype.card_le_of_injective (fun C : G.cliqueFinset 3 ↦ ⟨f C.1 C.2, hfTri C.1 C.2⟩) ?_
  intro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ hEq
  apply Subtype.ext
  dsimp only
  have hf : f C₁ hC₁ = f C₂ hC₂ := congrArg Subtype.val hEq
  rw [hfEq C₁ hC₁, hfEq C₂ hC₂, hf]

/-! ### 2. Shared Locally-Sparse Asymptotic Independence-Number Reduction -/

/-- If a family of graphs `G m` on $\mathcal{S}_m$ has maximum degree $\le A m^a$ and at most
$B m! m^b$ triangles for all $m \ge m_1$, with $a \ge 1$ and $b + 1 \le 2a$, then
$\alpha(G_m) = \Omega\bigl(\frac{m! \log_2 m}{m^a}\bigr)$. -/
theorem indepNum_lower_asymptotic_of_degree_triangle_bounds
    (G : ∀ m : ℕ, SimpleGraph (Equiv.Perm (Fin m)))
    [∀ m, DecidableRel (G m).Adj]
    {a b A B m₁ : ℕ} (ha : 1 ≤ a) (hgap : b + 1 ≤ 2 * a) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hdeg : ∀ m, m₁ ≤ m → ∀ v : Equiv.Perm (Fin m), (G m).degree v ≤ A * m ^ a)
    (htri : ∀ m, m₁ ≤ m → ((G m).cliqueFinset 3).card ≤ B * m.factorial * m ^ b) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀,
      c * ((m.factorial : ℝ) * Real.logb 2 (m : ℝ) / (m : ℝ) ^ a) ≤ ((G m).indepNum : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  have hB_ge : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := Real.log 2 / (40 * (A : ℝ))
  let thresh : ℝ := 8 * (Real.log 8 + (1 / 2 : ℝ) * Real.log (B : ℝ))
  let m₀ : ℕ := max m₁ (max 3 (Nat.ceil (Real.exp thresh) + 1))
  refine ⟨c, by positivity, m₀, fun m hm ↦ ?_⟩
  have hm₁ : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm3 : 3 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_exp : Real.exp thresh ≤ (m : ℝ) := by
    have hceil : Nat.ceil (Real.exp thresh) ≤ m := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by
    have : 1 < m := by omega
    exact_mod_cast this
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hlogm_ge : thresh ≤ Real.log (m : ℝ) := by
    rw [← Real.log_exp thresh]
    exact Real.log_le_log (Real.exp_pos thresh) hm_exp
  have hma_pos : (0 : ℝ) < (m : ℝ) ^ a := by positivity
  have hlogm_lt_ma : Real.log (m : ℝ) < (m : ℝ) ^ a := by
    have h1 : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hm_pos
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ a := by
      calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (m : ℝ) ^ a := pow_le_pow_right₀ hm_gt1.le ha
    linarith
  have hcardV : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) = (m.factorial : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hN_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hlogb_eq : Real.log (m : ℝ) = Real.log 2 * Real.logb 2 (m : ℝ) := by
    rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
  have htarget_eq :
      c * ((m.factorial : ℝ) * Real.logb 2 (m : ℝ) / (m : ℝ) ^ a) =
        (1 / (40 * (A : ℝ))) * ((m.factorial : ℝ) * Real.log (m : ℝ) / (m : ℝ) ^ a) := by
    dsimp only [c]
    rw [hlogb_eq]
    ring
  rw [htarget_eq]
  let Δ : ℕ := (G m).maxDegree
  have hΔ_le : (Δ : ℝ) ≤ (A : ℝ) * (m : ℝ) ^ a := by
    have hnat : Δ ≤ A * m ^ a := (G m).maxDegree_le_of_forall_degree_le _ (hdeg m hm₁)
    exact_mod_cast hnat
  by_cases hsmall : (Δ : ℝ) ≤ (m : ℝ) ^ a / Real.log (m : ℝ)
  · have hgreedy := (G m).div_maxDegree_add_one_le_indepNum
    rw [hcardV] at hgreedy
    have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ a / Real.log (m : ℝ) :=
      (one_le_div hlogm_pos).mpr hlogm_lt_ma.le
    have hden_le : (Δ : ℝ) + 1 ≤ 2 * ((m : ℝ) ^ a / Real.log (m : ℝ)) := by linarith
    have hstep1 :
        (1 / 2 : ℝ) * ((m.factorial : ℝ) * Real.log (m : ℝ) / (m : ℝ) ^ a) ≤
          (m.factorial : ℝ) / ((Δ : ℝ) + 1) := by
      rw [show (1 / 2 : ℝ) * ((m.factorial : ℝ) * Real.log (m : ℝ) / (m : ℝ) ^ a) =
          (m.factorial : ℝ) / (2 * ((m : ℝ) ^ a / Real.log (m : ℝ))) by field_simp]
      exact div_le_div_of_nonneg_left hN_pos.le (by positivity) hden_le
    have hc_le : (1 / (40 * (A : ℝ))) ≤ (1 / 2 : ℝ) := by
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hfac_nonneg : 0 ≤ (m.factorial : ℝ) * Real.log (m : ℝ) / (m : ℝ) ^ a := by positivity
    exact (mul_le_mul_of_nonneg_right hc_le hfac_nonneg).trans (hstep1.trans hgreedy)
  · push Not at hsmall
    have hΔ_gt1 : (1 : ℝ) < (Δ : ℝ) :=
      ((one_lt_div hlogm_pos).mpr hlogm_lt_ma).trans hsmall
    have hΔ_ge1 : 1 ≤ Δ := by
      have : (1 : ℕ) < Δ := by exact_mod_cast hΔ_gt1
      omega
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
    let T : ℝ := (B : ℝ) * (m.factorial : ℝ) * (m : ℝ) ^ b
    have hT_bound : (((G m).cliqueFinset 3).card : ℝ) ≤ T := by
      dsimp only [T]
      exact_mod_cast htri m hm₁
    have hVT : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≤ T := by
      rw [hcardV]
      have hmb : (1 : ℝ) ≤ (m : ℝ) ^ b := one_le_pow₀ hm_gt1.le
      have hBmb : (1 : ℝ) ≤ (B : ℝ) * (m : ℝ) ^ b :=
        one_le_mul_of_one_le_of_one_le hB_ge hmb
      dsimp only [T]
      nlinarith
    have hbol := (G m).indepNum_ge_maxDegree_of_cliqueFinset_three_le hΔ_ge1 hT_bound hVT
    rw [hcardV] at hbol
    have hTdiv : T / (m.factorial : ℝ) = (B : ℝ) * (m : ℝ) ^ b := by
      dsimp only [T]; field_simp
    rw [hTdiv] at hbol
    have hlogΔ : (a : ℝ) * Real.log (m : ℝ) - Real.log (Real.log (m : ℝ)) ≤ Real.log (Δ : ℝ) := by
      have h1 : Real.log ((m : ℝ) ^ a / Real.log (m : ℝ)) ≤ Real.log (Δ : ℝ) :=
        Real.log_le_log (by positivity) hsmall.le
      rw [Real.log_div hma_pos.ne' hlogm_pos.ne', Real.log_pow] at h1
      exact h1
    have hlogT : Real.log ((B : ℝ) * (m : ℝ) ^ b) =
        Real.log (B : ℝ) + (b : ℝ) * Real.log (m : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hloglog : Real.log (Real.log (m : ℝ)) ≤ Real.log 8 + (1 / 8 : ℝ) * Real.log (m : ℝ) := by
      have hsplit : Real.log (Real.log (m : ℝ)) =
          Real.log 8 + Real.log (Real.log (m : ℝ) / 8) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        congr 1; ring
      rw [hsplit]
      linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log (m : ℝ) / 8 by positivity)]
    have hgap_r : (1 / 2 : ℝ) ≤ (a : ℝ) - (1 / 2 : ℝ) * (b : ℝ) := by
      have hgap_cast : (b : ℝ) + 1 ≤ 2 * (a : ℝ) := by exact_mod_cast hgap
      linarith
    have hbracket : (1 / 4 : ℝ) * Real.log (m : ℝ) ≤
        Real.log (Δ : ℝ) - (1 / 2 : ℝ) * Real.log ((B : ℝ) * (m : ℝ) ^ b) := by
      rw [hlogT]
      dsimp only [thresh] at hlogm_ge
      nlinarith
    have hcoef : (m.factorial : ℝ) / (10 * ((A : ℝ) * (m : ℝ) ^ a)) ≤
        (m.factorial : ℝ) / (10 * (Δ : ℝ)) :=
      div_le_div_of_nonneg_left hN_pos.le (by positivity) (by linarith)
    have hmul :
        (m.factorial : ℝ) / (10 * ((A : ℝ) * (m : ℝ) ^ a)) * ((1 / 4 : ℝ) * Real.log (m : ℝ)) ≤
          (m.factorial : ℝ) / (10 * (Δ : ℝ)) *
            (Real.log (Δ : ℝ) - (1 / 2 : ℝ) * Real.log ((B : ℝ) * (m : ℝ) ^ b)) :=
      mul_le_mul hcoef hbracket (by positivity) (by positivity)
    have hrew :
        (1 / (40 * (A : ℝ))) * ((m.factorial : ℝ) * Real.log (m : ℝ) / (m : ℝ) ^ a) =
          (m.factorial : ℝ) / (10 * ((A : ℝ) * (m : ℝ) ^ a)) *
            ((1 / 4 : ℝ) * Real.log (m : ℝ)) := by
      ring
    rw [hrew]
    exact hmul.trans hbol

/-! ### 3. One-Point Translocations and Ulam Distance Characterization -/

/-- One-point translocation $\mathrm{Tr}_{u,p}(\omega)$ removing the symbol $\omega(u)$ from
position `u` and re-inserting it at position `p`. -/
def onePointTransloc {m : ℕ} (u p : Fin m) (ω : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  ω * insertShift p u

lemma onePointTransloc_def {m : ℕ} (u p : Fin m) (ω : Equiv.Perm (Fin m)) :
    onePointTransloc u p ω = ω * insertShift p u := rfl

@[simp]
lemma onePointTransloc_apply_self {m : ℕ} (u p : Fin m) (ω : Equiv.Perm (Fin m)) :
    onePointTransloc u p ω p = ω u := by
  simp [onePointTransloc_def]

@[simp]
lemma onePointTransloc_symm_apply {m : ℕ} (u p : Fin m) (ω : Equiv.Perm (Fin m)) (y : Fin m) :
    (onePointTransloc u p ω).symm y = insertShift u p (ω.symm y) := by
  change (ω * insertShift p u).symm y = _
  rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, insertShift_symm]

/-- Apply a list of one-point translocations left-to-right to a permutation `ω`. -/
def applyTranslocSeq {m : ℕ} (ω : Equiv.Perm (Fin m)) (S : List (Fin m × Fin m)) :
    Equiv.Perm (Fin m) :=
  S.foldl (fun τ op ↦ onePointTransloc op.1 op.2 τ) ω

@[simp]
lemma applyTranslocSeq_nil {m : ℕ} (ω : Equiv.Perm (Fin m)) :
    applyTranslocSeq ω [] = ω := rfl

@[simp]
lemma applyTranslocSeq_cons {m : ℕ} (ω : Equiv.Perm (Fin m)) (op : Fin m × Fin m)
    (S : List (Fin m × Fin m)) :
    applyTranslocSeq ω (op :: S) = applyTranslocSeq (onePointTransloc op.1 op.2 ω) S := rfl

lemma applyTranslocSeq_append {m : ℕ} (ω : Equiv.Perm (Fin m))
    (S₁ S₂ : List (Fin m × Fin m)) :
    applyTranslocSeq ω (S₁ ++ S₂) = applyTranslocSeq (applyTranslocSeq ω S₁) S₂ :=
  List.foldl_append

private lemma orderEmbOfFin_cast_eq {α : Type*} [LinearOrder α] {a b : ℕ} (S : Finset α)
    (ha : S.card = a) (hb : S.card = b) (i : Fin a) (j : Fin b) (hij : i.val = j.val) :
    S.orderEmbOfFin ha i = S.orderEmbOfFin hb j := by
  subst ha hb
  exact congrArg (S.orderEmbOfFin rfl) (Fin.ext hij)

private lemma exists_order_preserving_symbols_of_translocSeq {m : ℕ} (π : Equiv.Perm (Fin m))
    (S : List (Fin m × Fin m)) :
    ∃ U : Finset (Fin m), m ≤ U.card + S.length ∧
      ∀ a ∈ U, ∀ b ∈ U, π.symm a < π.symm b ↔
        (applyTranslocSeq π S).symm a < (applyTranslocSeq π S).symm b := by
  induction S generalizing π with
  | nil =>
    refine ⟨Finset.univ, by simp, fun _ _ _ _ ↦ Iff.rfl⟩
  | cons op S ih =>
    let π' := onePointTransloc op.1 op.2 π
    obtain ⟨U', hU'card, hU'ord⟩ := ih π'
    let U : Finset (Fin m) := U'.erase (π op.1)
    refine ⟨U, ?_, ?_⟩
    · have herase : U'.card ≤ U.card + 1 := by
        dsimp only [U]
        by_cases hmem : π op.1 ∈ U'
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      simp only [List.length_cons]
      omega
    · intro a ha b hb
      have ha' := Finset.mem_erase.mp ha
      have hb' := Finset.mem_erase.mp hb
      have ha_ne : π.symm a ≠ op.1 := fun h ↦ ha'.1 (by rw [← h, Equiv.apply_symm_apply])
      have hb_ne : π.symm b ≠ op.1 := fun h ↦ hb'.1 (by rw [← h, Equiv.apply_symm_apply])
      rw [applyTranslocSeq_cons, ← hU'ord a ha'.2 b hb'.2]
      simp only [π', onePointTransloc_symm_apply]
      exact (insertShift_lt_iff ha_ne hb_ne).symm

private lemma card_le_permLCS_of_order_preserving_symbols {m : ℕ} {π σ : Equiv.Perm (Fin m)}
    {U : Finset (Fin m)}
    (hord : ∀ a ∈ U, ∀ b ∈ U, π.symm a < π.symm b ↔ σ.symm a < σ.symm b) :
    U.card ≤ permLCS π σ := by
  let I : Finset (Fin m) := U.image π.symm
  let J : Finset (Fin m) := U.image σ.symm
  have hI : I.card = U.card := Finset.card_image_of_injective U π.symm.injective
  have hJ : J.card = U.card := Finset.card_image_of_injective U σ.symm.injective
  let f : Fin U.card → Fin m := fun k ↦ σ.symm (π (I.orderEmbOfFin hI k))
  have hf_mem : ∀ k : Fin U.card, f k ∈ J := fun k ↦ by
    have hmemI : I.orderEmbOfFin hI k ∈ I := I.orderEmbOfFin_mem hI k
    obtain ⟨a, haU, haeq⟩ := Finset.mem_image.mp hmemI
    have hπa : π (I.orderEmbOfFin hI k) = a := by rw [← haeq, Equiv.apply_symm_apply]
    exact Finset.mem_image.mpr ⟨a, haU, by simp [f, hπa]⟩
  have hf_mono : StrictMono f := fun k₁ k₂ hk ↦ by
    have hltI : I.orderEmbOfFin hI k₁ < I.orderEmbOfFin hI k₂ := (I.orderEmbOfFin hI).strictMono hk
    obtain ⟨a₁, ha₁U, ha₁eq⟩ := Finset.mem_image.mp (I.orderEmbOfFin_mem hI k₁)
    obtain ⟨a₂, ha₂U, ha₂eq⟩ := Finset.mem_image.mp (I.orderEmbOfFin_mem hI k₂)
    have hπ₁ : π (I.orderEmbOfFin hI k₁) = a₁ := by rw [← ha₁eq, Equiv.apply_symm_apply]
    have hπ₂ : π (I.orderEmbOfFin hI k₂) = a₂ := by rw [← ha₂eq, Equiv.apply_symm_apply]
    simp only [f, hπ₁, hπ₂]
    exact (hord a₁ ha₁U a₂ ha₂U).mp (by rwa [ha₁eq, ha₂eq])
  have hf_eq : OrderEmbedding.ofStrictMono f hf_mono = J.orderEmbOfFin hJ :=
    Finset.orderEmbOfFin_unique' hJ hf_mem
  have hsubeq : List.ofFn (subseq π I) = List.ofFn (subseq σ J) := by
    refine List.ext_getElem (by simp [hI, hJ]) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_ofFn, subseq_apply]
    have hkU : k < U.card := by simpa [hI] using hk₁
    have hIcast : I.orderEmbOfFin rfl ⟨k, by simpa using hk₁⟩ = I.orderEmbOfFin hI ⟨k, hkU⟩ :=
      orderEmbOfFin_cast_eq I rfl hI _ _ rfl
    have hJcast : J.orderEmbOfFin rfl ⟨k, by simpa using hk₂⟩ = J.orderEmbOfFin hJ ⟨k, hkU⟩ :=
      orderEmbOfFin_cast_eq J rfl hJ _ _ rfl
    rw [hIcast, hJcast, ← hf_eq]
    change π (I.orderEmbOfFin hI ⟨k, hkU⟩) = σ (f ⟨k, hkU⟩)
    simp [f]
  have hsubπ : List.Sublist (List.ofFn (subseq π I)) (List.ofFn π) := ofFn_subseq_sublist π I
  have hsubσ : List.Sublist (List.ofFn (subseq π I)) (List.ofFn σ) :=
    hsubeq ▸ ofFn_subseq_sublist σ J
  have hle := List.length_le_lcsLength_of_sublist hsubπ hsubσ
  rw [List.length_ofFn, hI, ← permLCS_def] at hle
  exact hle

/-- Every translocation sequence from `π` to `σ` has length at least
$d_{\mathrm{U}}(\pi, \sigma)$. -/
theorem permUlamDist_applyTranslocSeq_le {m : ℕ} (π : Equiv.Perm (Fin m))
    (S : List (Fin m × Fin m)) :
    permUlamDist π (applyTranslocSeq π S) ≤ S.length := by
  obtain ⟨U, hUcard, hUord⟩ := exists_order_preserving_symbols_of_translocSeq π S
  have hlcs := card_le_permLCS_of_order_preserving_symbols hUord
  rw [permUlamDist_def]
  omega

private lemma exists_common_order_preserving_symbols {m : ℕ} (π σ : Equiv.Perm (Fin m)) :
    ∃ U : Finset (Fin m), U.card = permLCS π σ ∧
      ∀ a ∈ U, ∀ b ∈ U, π.symm a < π.symm b ↔ σ.symm a < σ.symm b := by
  obtain ⟨w, hwπ, hwσ, hlen⟩ :=
    List.exists_sublist_length_eq_lcsLength (List.ofFn π) (List.ofFn σ)
  obtain ⟨I, hI⟩ := exists_finset_ofFn_subseq_eq_of_sublist π hwπ
  obtain ⟨J, hJ⟩ := exists_finset_ofFn_subseq_eq_of_sublist σ hwσ
  have hIJ : I.card = J.card := by
    have h1 := congrArg List.length hI
    have h2 := congrArg List.length hJ
    simp only [List.length_ofFn] at h1 h2
    omega
  have hsub_eq : ∀ k : Fin I.card,
      π (I.orderEmbOfFin rfl k) = σ (J.orderEmbOfFin hIJ.symm k) := by
    intro k
    have hk := congrArg (fun l : List (Fin m) ↦ l[k.val]?) (hI.trans hJ.symm)
    simp only [List.getElem?_ofFn, k.isLt, show k.val < J.card by omega, ↓reduceDIte,
      subseq_apply] at hk
    have h1 := Option.some.inj hk
    have hJcast : J.orderEmbOfFin rfl ⟨k.val, by omega⟩ = J.orderEmbOfFin hIJ.symm k :=
      orderEmbOfFin_cast_eq J rfl hIJ.symm _ _ rfl
    exact h1.trans (congrArg σ hJcast)
  let U : Finset (Fin m) := I.image π
  have hUcard : U.card = permLCS π σ := by
    rw [Finset.card_image_of_injective _ π.injective]
    have h1 := congrArg List.length hI
    rw [List.length_ofFn] at h1
    rw [h1, hlen, ← permLCS_def]
  refine ⟨U, hUcard, fun a ha b hb ↦ ?_⟩
  obtain ⟨ia, hiaI, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ib, hibI, rfl⟩ := Finset.mem_image.mp hb
  let ka : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨ia, hiaI⟩
  let kb : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨ib, hibI⟩
  have hka : I.orderEmbOfFin rfl ka = ia := congrArg Subtype.val
    ((I.orderIsoOfFin rfl).apply_symm_apply ⟨ia, hiaI⟩)
  have hkb : I.orderEmbOfFin rfl kb = ib := congrArg Subtype.val
    ((I.orderIsoOfFin rfl).apply_symm_apply ⟨ib, hibI⟩)
  have hσa : σ.symm (π ia) = J.orderEmbOfFin hIJ.symm ka := by
    rw [← hka, hsub_eq ka, Equiv.symm_apply_apply]
  have hσb : σ.symm (π ib) = J.orderEmbOfFin hIJ.symm kb := by
    rw [← hkb, hsub_eq kb, Equiv.symm_apply_apply]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hσa, hσb, ← hka, ← hkb]
  simp only [OrderEmbedding.lt_iff_lt]

private lemma exists_translocSeq_of_compl_card {m : ℕ} :
    ∀ (k : ℕ) (ω σ : Equiv.Perm (Fin m)) (U : Finset (Fin m)),
      Uᶜ.card = k → (∀ a ∈ U, ∀ b ∈ U, ω.symm a < ω.symm b ↔ σ.symm a < σ.symm b) →
      ∃ S : List (Fin m × Fin m), S.length = k ∧ applyTranslocSeq ω S = σ := by
  intro k
  induction k with
  | zero =>
    intro ω σ U hUc hord
    have hU : U = Finset.univ := by
      have h0 : Uᶜ = ∅ := Finset.card_eq_zero.mp hUc
      ext a
      simp only [Finset.mem_univ, iff_true]
      by_contra ha
      exact Finset.notMem_empty a (h0 ▸ Finset.mem_compl.mpr ha)
    let e : Fin m ≃o Fin m :=
      { toEquiv := ω.trans σ.symm
        map_rel_iff' := fun {i j} ↦ by
          change σ.symm (ω i) ≤ σ.symm (ω j) ↔ i ≤ j
          rcases eq_or_ne i j with rfl | hne
          · simp
          · rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
            have h1 := hord (ω i) (hU ▸ Finset.mem_univ _) (ω j) (hU ▸ Finset.mem_univ _)
            simp only [Equiv.symm_apply_apply] at h1
            simp [h1, hne, σ.symm.injective.eq_iff, ω.injective.eq_iff] }
    have he : e = OrderIso.refl (Fin m) := Subsingleton.elim _ _
    refine ⟨[], rfl, ?_⟩
    apply Equiv.ext
    intro i
    have hi := congrArg (fun f : Fin m ≃o Fin m ↦ f i) he
    exact (Equiv.symm_apply_eq σ).mp hi
  | succ k ih =>
    intro ω σ U hUc hord
    obtain ⟨x, hxUc⟩ := Finset.card_pos.mp (by omega : 0 < Uᶜ.card)
    have hxU : x ∉ U := Finset.mem_compl.mp hxUc
    cases m with
    | zero => exact x.elim0
    | succ n =>
      let u : Fin (n + 1) := ω.symm x
      let B : Finset (Fin (n + 1)) := (U.filter fun a ↦ σ.symm a < σ.symm x).image ω.symm
      let A : Finset (Fin (n + 1)) := (U.filter fun a ↦ σ.symm x < σ.symm a).image ω.symm
      have hBu : u ∉ B := by
        intro hmem
        obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hmem
        exact hxU (ω.symm.injective haeq ▸ (Finset.mem_filter.mp ha).1)
      have hAu : u ∉ A := by
        intro hmem
        obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hmem
        exact hxU (ω.symm.injective haeq ▸ (Finset.mem_filter.mp ha).1)
      have hBA : ∀ b ∈ B, ∀ a ∈ A, b < a := by
        intro b hb a ha
        obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp ha
        have hxb' := Finset.mem_filter.mp hxb
        have hxa' := Finset.mem_filter.mp hxa
        exact (hord xb hxb'.1 xa hxa'.1).mpr (lt_trans hxb'.2 hxa'.2)
      obtain ⟨p, hBp, hAp⟩ := exists_insertShift_gap u B A hBu hAu hBA
      let ω' : Equiv.Perm (Fin (n + 1)) := onePointTransloc u p ω
      let U' : Finset (Fin (n + 1)) := insert x U
      have hU'c : U'ᶜ.card = k := by
        have hcardU' : U'.card = U.card + 1 := Finset.card_insert_of_notMem hxU
        have hUcard : U.card + Uᶜ.card = n + 1 := by
          rw [Finset.card_compl, Fintype.card_fin]
          have := Finset.card_le_univ U
          rw [Fintype.card_fin] at this
          omega
        rw [Finset.card_compl, Fintype.card_fin, hcardU']
        omega
      have hord' : ∀ a ∈ U', ∀ b ∈ U', ω'.symm a < ω'.symm b ↔ σ.symm a < σ.symm b := by
        intro a ha b hb
        simp only [ω', onePointTransloc_symm_apply]
        rcases Finset.mem_insert.mp ha with haeq | haU <;>
          rcases Finset.mem_insert.mp hb with hbeq | hbU
        · rw [haeq, hbeq]; simp
        · rw [haeq, show ω.symm x = u from rfl, insertShift_self]
          have hne : b ≠ x := fun h ↦ hxU (h ▸ hbU)
          rcases lt_or_gt_of_ne (σ.symm.injective.ne hne) with hlt | hgt
          · have hmemB : ω.symm b ∈ B :=
              Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbU, hlt⟩, rfl⟩
            exact ⟨fun h ↦ absurd (lt_trans h (hBp _ hmemB)) (lt_irrefl _),
              fun h ↦ absurd (lt_trans hlt h) (lt_irrefl _)⟩
          · have hmemA : ω.symm b ∈ A :=
              Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbU, hgt⟩, rfl⟩
            exact ⟨fun _ ↦ hgt, fun _ ↦ hAp _ hmemA⟩
        · rw [hbeq, show ω.symm x = u from rfl, insertShift_self]
          have hne : a ≠ x := fun h ↦ hxU (h ▸ haU)
          rcases lt_or_gt_of_ne (σ.symm.injective.ne hne) with hlt | hgt
          · have hmemB : ω.symm a ∈ B :=
              Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haU, hlt⟩, rfl⟩
            exact ⟨fun _ ↦ hlt, fun _ ↦ hBp _ hmemB⟩
          · have hmemA : ω.symm a ∈ A :=
              Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haU, hgt⟩, rfl⟩
            exact ⟨fun h ↦ absurd (lt_trans h (hAp _ hmemA)) (lt_irrefl _),
              fun h ↦ absurd (lt_trans h hgt) (lt_irrefl _)⟩
        · have hane : ω.symm a ≠ u := fun h ↦ hxU (ω.symm.injective h ▸ haU)
          have hbne : ω.symm b ≠ u := fun h ↦ hxU (ω.symm.injective h ▸ hbU)
          rw [insertShift_lt_iff hane hbne]
          exact hord a haU b hbU
      obtain ⟨S', hS'len, hS'eq⟩ := ih ω' σ U' hU'c hord'
      exact ⟨(u, p) :: S', by simp [hS'len], by simpa [ω'] using hS'eq⟩

/-- **Translocation characterization of Ulam distance**: the minimum number of one-point
translocations transforming `π` into `σ` equals $d_{\mathrm{U}}(\pi, \sigma)$. -/
theorem isLeast_translocSeq_length_eq_permUlamDist {m : ℕ} (π σ : Equiv.Perm (Fin m)) :
    IsLeast { h : ℕ | ∃ S : List (Fin m × Fin m), S.length = h ∧ applyTranslocSeq π S = σ }
      (permUlamDist π σ) := by
  constructor
  · obtain ⟨U, hUcard, hUord⟩ := exists_common_order_preserving_symbols π σ
    have hUc : Uᶜ.card = permUlamDist π σ := by
      rw [Finset.card_compl, Fintype.card_fin, hUcard, permUlamDist_def]
    exact exists_translocSeq_of_compl_card (permUlamDist π σ) π σ U hUc hUord
  · rintro h ⟨S, rfl, rfl⟩
    exact permUlamDist_applyTranslocSeq_le π S

/-! ### 4. Close-Endpoint Translocation Sequences -/

/-- State trajectory of a length-`h` translocation sequence `S` starting from `π`. -/
def translocPerm {m h : ℕ} (π : Equiv.Perm (Fin m)) (S : Fin h → Fin m × Fin m) :
    Fin (h + 1) → Equiv.Perm (Fin m) :=
  Fin.induction π (fun k ω ↦ onePointTransloc (S k).1 (S k).2 ω)

lemma translocPerm_zero {m h : ℕ} (π : Equiv.Perm (Fin m)) (S : Fin h → Fin m × Fin m) :
    translocPerm π S 0 = π := rfl

lemma translocPerm_succ {m h : ℕ} (π : Equiv.Perm (Fin m)) (S : Fin h → Fin m × Fin m)
    (k : Fin h) :
    translocPerm π S k.succ = onePointTransloc (S k).1 (S k).2 (translocPerm π S k.castSucc) :=
  Fin.induction_succ _ _ k

lemma translocPerm_last {m h : ℕ} (π : Equiv.Perm (Fin m)) (S : Fin h → Fin m × Fin m) :
    translocPerm π S (Fin.last h) = applyTranslocSeq π (List.ofFn S) := by
  induction h generalizing π with
  | zero =>
    simp [translocPerm_zero]
  | succ h ih =>
    rw [List.ofFn_succ, applyTranslocSeq_cons]
    let S' : Fin h → Fin m × Fin m := fun i ↦ S i.succ
    have hshift : ∀ t : Fin (h + 1),
        translocPerm π S t.succ = translocPerm (onePointTransloc (S 0).1 (S 0).2 π) S' t := by
      intro t
      induction t using Fin.induction with
      | zero => exact translocPerm_succ π S 0
      | succ k ihk =>
        rw [translocPerm_succ π S k.succ, translocPerm_succ _ S' k]
        exact congrArg (onePointTransloc (S k.succ).1 (S k.succ).2) ihk
    exact (hshift (Fin.last h)).trans (ih _ S')

/-- The symbol value moved at step `k` of translocation sequence `S` starting from `π`. -/
def movedSym {m h : ℕ} (π : Equiv.Perm (Fin m)) (S : Fin h → Fin m × Fin m) (k : Fin h) : Fin m :=
  translocPerm π S k.castSucc (S k).1

/-- Simulation reconstruction: the sequence of moved symbol values and insertion positions uniquely
determines the translocation sequence `S`. -/
lemma translocSeq_eq_of_movedSym_eq {m h : ℕ} (π : Equiv.Perm (Fin m))
    {S₁ S₂ : Fin h → Fin m × Fin m}
    (hmoved : ∀ k : Fin h, movedSym π S₁ k = movedSym π S₂ k)
    (hp : ∀ k : Fin h, (S₁ k).2 = (S₂ k).2) : S₁ = S₂ := by
  have hperm : ∀ t : Fin (h + 1), translocPerm π S₁ t = translocPerm π S₂ t := by
    intro t
    induction t using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have hu : (S₁ k).1 = (S₂ k).1 := by
        have hm := hmoved k
        simp only [movedSym, ih] at hm
        exact (translocPerm π S₂ k.castSucc).injective hm
      rw [translocPerm_succ, translocPerm_succ, ih, hu, hp k]
  funext k
  have hu : (S₁ k).1 = (S₂ k).1 := by
    have hm := hmoved k
    simp only [movedSym, hperm k.castSucc] at hm
    exact (translocPerm π S₂ k.castSucc).injective hm
  exact Prod.ext hu (hp k)

/-- After the last step `k` moving symbol `x`, its position drifts by at most `h - (k + 1)`. -/
lemma abs_sub_translocPerm_symm_le {m h : ℕ} (π : Equiv.Perm (Fin m))
    (S : Fin h → Fin m × Fin m) (k : Fin h)
    (hlast : ∀ j : Fin h, k < j → movedSym π S j ≠ movedSym π S k) :
    |(((translocPerm π S (Fin.last h)).symm (movedSym π S k)).val : ℤ) -
      ((S k).2.val : ℤ)| ≤ (h : ℤ) := by
  let x : Fin m := movedSym π S k
  have haux : ∀ t : Fin (h + 1), k.val + 1 ≤ t.val →
      |(((translocPerm π S t).symm x).val : ℤ) - ((S k).2.val : ℤ)| ≤
        (t.val : ℤ) - ((k.val + 1 : ℕ) : ℤ) := by
    intro t
    induction t using Fin.induction with
    | zero => intro h0; simp only [Fin.val_zero] at h0; omega
    | succ j ih =>
      intro hkj
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hkj) with hjk | hkj_lt
      · have hkj_eq : j = k := Fin.ext hjk.symm
        subst hkj_eq
        have hpos : (translocPerm π S j.succ).symm x = (S j).2 := by
          rw [translocPerm_succ, onePointTransloc_symm_apply]
          simp [x, movedSym]
        rw [hpos, sub_self, abs_zero]
        omega
      · have hkj' : k < j := Fin.lt_def.mpr hkj_lt
        have hne_sym : movedSym π S j ≠ x := hlast j hkj'
        have hne_pos : (translocPerm π S j.castSucc).symm x ≠ (S j).1 := by
          intro h
          apply hne_sym
          simp only [movedSym, ← h, Equiv.apply_symm_apply]
        have hstep := abs_sub_insertShift_le_one (b := (S j).2) hne_pos
        rw [translocPerm_succ, onePointTransloc_symm_apply]
        have hprev := ih (by simp only [Fin.val_castSucc]; omega)
        have htri := abs_add_le
          (((insertShift (S j).1 (S j).2 ((translocPerm π S j.castSucc).symm x)).val : ℤ) -
            (((translocPerm π S j.castSucc).symm x).val : ℤ))
          ((((translocPerm π S j.castSucc).symm x).val : ℤ) - ((S k).2.val : ℤ))
        simp only [sub_add_sub_cancel] at htri
        simp only [Fin.val_succ, Fin.val_castSucc] at hprev ⊢
        push_cast at hprev ⊢
        linarith
  have hfinal := haux (Fin.last h) (by simp only [Fin.val_last]; omega)
  simp only [Fin.val_last] at hfinal
  dsimp only [x] at hfinal
  omega

/-- Length-`h` translocation sequences from `π` whose endpoint lies within Ulam distance `t`
of `π`. -/
def closeTranslocSeqs (m t h : ℕ) (π : Equiv.Perm (Fin m)) : Finset (Fin h → Fin m × Fin m) :=
  Finset.univ.filter fun S ↦
    permUlamDist π (applyTranslocSeq π (List.ofFn S)) ≤ t

lemma mem_closeTranslocSeqs_iff {m t h : ℕ} {π : Equiv.Perm (Fin m)}
    {S : Fin h → Fin m × Fin m} :
    S ∈ closeTranslocSeqs m t h π ↔
      permUlamDist π (applyTranslocSeq π (List.ofFn S)) ≤ t := by
  simp [closeTranslocSeqs]

/-- Uniform upper bound $O_t(m^{t + h})$ on length-`h` close-endpoint translocation sequences
for all $m \ge 1$, $\pi \in \mathcal{S}_m$, and $h \le 2t$. -/
theorem card_closeTranslocSeqs_le (t : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (m h : ℕ), 1 ≤ m → ∀ (π : Equiv.Perm (Fin m)), h ≤ 2 * t →
      (closeTranslocSeqs m t h π).card ≤ C * m ^ (t + h) := by
  let B : ℕ := (2 * t + 1) ^ (2 * t) * 2 ^ (2 * t) * (6 * t + 1) ^ (2 * t)
  refine ⟨(2 * t + 1) * B, Nat.mul_pos (by omega) (by positivity), fun m h hm π hh ↦ ?_⟩
  classical
  let Rset : (Fin h → Fin m × Fin m) → Finset (Fin m) := fun S ↦
    Finset.univ.image (movedSym π S)
  let E : ℕ → Finset (Fin h → Fin m × Fin m) := fun s ↦
    (closeTranslocSeqs m t h π).filter fun S ↦ (Rset S).card = s
  have hcov : closeTranslocSeqs m t h π ⊆ (Finset.range (h + 1)).biUnion E := by
    intro S hS
    refine Finset.mem_biUnion.mpr ⟨(Rset S).card, Finset.mem_range.mpr ?_,
      Finset.mem_filter.mpr ⟨hS, rfl⟩⟩
    have hle : (Rset S).card ≤ h :=
      Finset.card_image_le.trans (by simp)
    omega
  have hEach : ∀ s ∈ Finset.range (h + 1), (E s).card ≤ B * m ^ (t + h) := by
    intro s hs_mem
    have hs_le_h : s ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem)
    have hsh_le : s ^ h ≤ (2 * t + 1) ^ (2 * t) := by
      calc s ^ h ≤ (2 * t + 1) ^ h := Nat.pow_le_pow_left (by omega) h
        _ ≤ (2 * t + 1) ^ (2 * t) := Nat.pow_le_pow_right (by omega) hh
    by_cases hst : s ≤ t
    · let Code := (Fin s → Fin m) × (Fin h → Fin s) × (Fin h → Fin m)
      let enc : E s → Code := fun S ↦
        have hcard : (Rset S.1).card = s := (Finset.mem_filter.mp S.2).2
        (fun i ↦ (Rset S.1).orderEmbOfFin hcard i,
         fun k ↦ ((Rset S.1).orderIsoOfFin hcard).symm
           ⟨movedSym π S.1 k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩,
         fun k ↦ (S.1 k).2)
      have hinj : Function.Injective enc := by
        intro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ hEq
        apply Subtype.ext
        have hc₁ : (Rset S₁).card = s := (Finset.mem_filter.mp hS₁).2
        have hc₂ : (Rset S₂).card = s := (Finset.mem_filter.mp hS₂).2
        have hR : (fun i ↦ (Rset S₁).orderEmbOfFin hc₁ i) =
            (fun i ↦ (Rset S₂).orderEmbOfFin hc₂ i) := congrArg Prod.fst hEq
        have hχ : (fun k ↦ ((Rset S₁).orderIsoOfFin hc₁).symm
            ⟨movedSym π S₁ k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩) =
            (fun k ↦ ((Rset S₂).orderIsoOfFin hc₂).symm
            ⟨movedSym π S₂ k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩) :=
          congrArg (fun c : Code ↦ c.2.1) hEq
        have hp : (fun k ↦ (S₁ k).2) = (fun k ↦ (S₂ k).2) :=
          congrArg (fun c : Code ↦ c.2.2) hEq
        refine translocSeq_eq_of_movedSym_eq π (fun k ↦ ?_) (fun k ↦ congrFun hp k)
        have h1 : (Rset S₁).orderEmbOfFin hc₁
            (((Rset S₁).orderIsoOfFin hc₁).symm
              ⟨movedSym π S₁ k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩) =
            movedSym π S₁ k :=
          congrArg Subtype.val (((Rset S₁).orderIsoOfFin hc₁).apply_symm_apply _)
        have h2 : (Rset S₂).orderEmbOfFin hc₂
            (((Rset S₂).orderIsoOfFin hc₂).symm
              ⟨movedSym π S₂ k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩) =
            movedSym π S₂ k :=
          congrArg Subtype.val (((Rset S₂).orderIsoOfFin hc₂).apply_symm_apply _)
        rw [← h1, ← h2, congrFun hχ k]
        exact congrFun hR _
      have hcard_E : (E s).card ≤ Fintype.card Code := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective enc hinj
      have hcard_Code : Fintype.card Code = s ^ h * m ^ (s + h) := by
        simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        rw [pow_add]; ring
      have hm_pow : m ^ (s + h) ≤ m ^ (t + h) := Nat.pow_le_pow_right hm (by omega)
      have hB_ge : (2 * t + 1) ^ (2 * t) ≤ B := by
        dsimp only [B]
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      calc (E s).card ≤ s ^ h * m ^ (s + h) := hcard_Code ▸ hcard_E
        _ ≤ (2 * t + 1) ^ (2 * t) * m ^ (t + h) := Nat.mul_le_mul hsh_le hm_pow
        _ ≤ B * m ^ (t + h) := Nat.mul_le_mul_right _ hB_ge
    · push Not at hst
      let ℓ : ℕ := s - t
      have hℓ_le_h : ℓ ≤ h := by omega
      let Code := (Fin s → Fin m) × (Fin h → Fin s) ×
        { K : Finset (Fin h) // K.card = ℓ } ×
        (Fin ℓ → Fin (6 * t + 1)) × (Fin (h - ℓ) → Fin m)
      have hex_code : ∀ S ∈ E s, ∃ c : Code,
          (∀ k : Fin h, movedSym π S k = c.1 (c.2.1 k)) ∧
          (∀ k : Fin h,
            if hk : k ∈ c.2.2.1.1 then
              (S k).2.val + 3 * t =
                (π.symm (movedSym π S k)).val +
                  (c.2.2.2.1 ((c.2.2.1.1.orderIsoOfFin c.2.2.1.2).symm ⟨k, hk⟩)).val
            else
              (S k).2 = c.2.2.2.2
                ((c.2.2.1.1ᶜ.orderIsoOfFin
                  (by rw [Finset.card_compl, Fintype.card_fin, c.2.2.1.2])).symm
                  ⟨k, Finset.mem_compl.mpr hk⟩)) := by
        intro S hS
        have hS_close := (mem_closeTranslocSeqs_iff).mp (Finset.mem_filter.mp hS).1
        have hcardR : (Rset S).card = s := (Finset.mem_filter.mp hS).2
        have htm : t ≤ m := by
          have : s ≤ m := hcardR ▸ (Finset.card_le_univ (Rset S)).trans_eq (Fintype.card_fin m)
          omega
        let τ := translocPerm π S (Fin.last h)
        have hdist : permUlamDist π τ ≤ t := by
          simpa [τ, translocPerm_last] using hS_close
        obtain ⟨U₀, hU₀card, hU₀ord⟩ := exists_common_order_preserving_symbols π τ
        have hmt_le : m - t ≤ U₀.card := by
          rw [hU₀card]; rw [permUlamDist_def] at hdist; omega
        obtain ⟨C, hCU₀, hCcard⟩ := Finset.exists_subset_card_eq hmt_le
        have hCord : ∀ a ∈ C, ∀ b ∈ C, π.symm a < π.symm b ↔ τ.symm a < τ.symm b :=
          fun a ha b hb ↦ hU₀ord a (hCU₀ ha) b (hCU₀ hb)
        have hC_pos_diff : ∀ x ∈ C, |((π.symm x).val : ℤ) - ((τ.symm x).val : ℤ)| ≤ (t : ℤ) := by
          intro x hx
          let I := C.image π.symm
          let J := C.image τ.symm
          have hI : I.card = m - t :=
            (Finset.card_image_of_injective _ π.symm.injective).trans hCcard
          have hJ : J.card = m - t :=
            (Finset.card_image_of_injective _ τ.symm.injective).trans hCcard
          let f : Fin (m - t) → Fin m := fun i ↦ τ.symm (π (I.orderEmbOfFin hI i))
          have hf_mem : ∀ i, f i ∈ J := fun i ↦ by
            obtain ⟨a, haC, haeq⟩ := Finset.mem_image.mp (I.orderEmbOfFin_mem hI i)
            have hπa : π (I.orderEmbOfFin hI i) = a := by rw [← haeq, Equiv.apply_symm_apply]
            exact Finset.mem_image.mpr ⟨a, haC, by simp [f, hπa]⟩
          have hf_mono : StrictMono f := fun i₁ i₂ hi ↦ by
            obtain ⟨a₁, ha₁C, ha₁eq⟩ := Finset.mem_image.mp (I.orderEmbOfFin_mem hI i₁)
            obtain ⟨a₂, ha₂C, ha₂eq⟩ := Finset.mem_image.mp (I.orderEmbOfFin_mem hI i₂)
            have hπ₁ : π (I.orderEmbOfFin hI i₁) = a₁ := by rw [← ha₁eq, Equiv.apply_symm_apply]
            have hπ₂ : π (I.orderEmbOfFin hI i₂) = a₂ := by rw [← ha₂eq, Equiv.apply_symm_apply]
            simp only [f, hπ₁, hπ₂]
            exact (hCord a₁ ha₁C a₂ ha₂C).mp
              (by rw [ha₁eq, ha₂eq]; exact (I.orderEmbOfFin hI).strictMono hi)
          have hf_eq : OrderEmbedding.ofStrictMono f hf_mono = J.orderEmbOfFin hJ :=
            Finset.orderEmbOfFin_unique' hJ hf_mem
          let idx : Fin (m - t) :=
            (I.orderIsoOfFin hI).symm ⟨π.symm x, Finset.mem_image_of_mem _ hx⟩
          have hIx : I.orderEmbOfFin hI idx = π.symm x :=
            congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply _)
          have hJx : J.orderEmbOfFin hJ idx = τ.symm x := by
            rw [← hf_eq]
            change τ.symm (π (I.orderEmbOfFin hI idx)) = τ.symm x
            rw [hIx, Equiv.apply_symm_apply]
          rw [← hIx, ← hJx]
          exact abs_sub_orderEmbOfFin_le htm hI hJ idx
        have hRC_ge : ℓ ≤ (Rset S ∩ C).card := by
          have hsub : Rset S ⊆ (Rset S ∩ C) ∪ Cᶜ := fun x hx ↦ by
            by_cases hxC : x ∈ C
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxC⟩)
            · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hxC)
          have hCc : Cᶜ.card = t := by rw [Finset.card_compl, Fintype.card_fin, hCcard]; omega
          have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [hcardR, hCc] at hle
          omega
        obtain ⟨Bsub, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hRC_ge
        let lastStep : Fin m → Fin h := fun x ↦
          if hx : (Finset.univ.filter fun k : Fin h ↦ movedSym π S k = x).Nonempty then
            (Finset.univ.filter fun k : Fin h ↦ movedSym π S k = x).max' hx
          else ⟨0, by omega⟩
        have hlast_prop : ∀ x ∈ Bsub, movedSym π S (lastStep x) = x ∧
            ∀ j : Fin h, lastStep x < j → movedSym π S j ≠ x := by
          intro x hx
          have hxR : x ∈ Rset S := (Finset.mem_inter.mp (hBsub hx)).1
          obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp hxR
          have hne : (Finset.univ.filter fun k : Fin h ↦ movedSym π S k = x).Nonempty :=
            ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
          have hmem := Finset.max'_mem _ hne
          refine ⟨by simp only [lastStep, hne, ↓reduceDIte]; exact (Finset.mem_filter.mp hmem).2,
            fun j hj hjeq ↦ ?_⟩
          have hjmem : j ∈ Finset.univ.filter fun k : Fin h ↦ movedSym π S k = x :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq⟩
          have hle := Finset.le_max' _ j hjmem
          simp only [lastStep, hne, ↓reduceDIte] at hj
          exact absurd (lt_of_lt_of_le hj hle) (lt_irrefl _)
        have hlast_inj : Set.InjOn lastStep (Bsub : Set _) := fun x₁ hx₁ x₂ hx₂ hEq ↦ by
          rw [← (hlast_prop x₁ hx₁).1, ← (hlast_prop x₂ hx₂).1, hEq]
        let K : Finset (Fin h) := Bsub.image lastStep
        have hKcard : K.card = ℓ := (Finset.card_image_of_injOn hlast_inj).trans hBcard
        have hK_bound : ∀ k ∈ K,
            |((S k).2.val : ℤ) - ((π.symm (movedSym π S k)).val : ℤ)| ≤ (3 * t : ℤ) := by
          intro k hk
          obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hk
          have hxprop := hlast_prop x hxB
          have hxC : x ∈ C := (Finset.mem_inter.mp (hBsub hxB)).2
          have h1 := abs_sub_translocPerm_symm_le π S (lastStep x)
            (fun j hj ↦ by rw [hxprop.1]; exact hxprop.2 j hj)
          have h2 := hC_pos_diff x hxC
          rw [hxprop.1] at h1 ⊢
          have htri := abs_add_le
            (((S (lastStep x)).2.val : ℤ) - (((τ.symm x).val : ℤ)))
            (((τ.symm x).val : ℤ) - ((π.symm x).val : ℤ))
          simp only [sub_add_sub_cancel] at htri
          rw [abs_sub_comm] at h1 h2
          dsimp only [τ] at htri h2
          omega
        let δ : Fin ℓ → Fin (6 * t + 1) := fun j ↦
          let k := K.orderEmbOfFin hKcard j
          ⟨((S k).2.val + 3 * t) - (π.symm (movedSym π S k)).val, by
            have hb := abs_le.mp (hK_bound k (K.orderEmbOfFin_mem hKcard j))
            omega⟩
        have hKccard : Kᶜ.card = h - ℓ := by rw [Finset.card_compl, Fintype.card_fin, hKcard]
        let pfree : Fin (h - ℓ) → Fin m := fun j ↦ (S (Kᶜ.orderEmbOfFin hKccard j)).2
        refine ⟨(fun i ↦ (Rset S).orderEmbOfFin hcardR i,
            fun k ↦ ((Rset S).orderIsoOfFin hcardR).symm
              ⟨movedSym π S k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩,
            ⟨K, hKcard⟩, δ, pfree), ?_, ?_⟩
        · intro k
          dsimp only
          exact (congrArg Subtype.val (((Rset S).orderIsoOfFin hcardR).apply_symm_apply
            ⟨movedSym π S k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)).symm
        · intro k
          split_ifs with hk
          · let j := (K.orderIsoOfFin hKcard).symm ⟨k, hk⟩
            have hkj : K.orderEmbOfFin hKcard j = k :=
              congrArg Subtype.val ((K.orderIsoOfFin hKcard).apply_symm_apply ⟨k, hk⟩)
            have hb := abs_le.mp (hK_bound k hk)
            dsimp only [δ]
            rw [hkj]
            omega
          · let j := (Kᶜ.orderIsoOfFin hKccard).symm ⟨k, Finset.mem_compl.mpr hk⟩
            have hkj : Kᶜ.orderEmbOfFin hKccard j = k :=
              congrArg Subtype.val ((Kᶜ.orderIsoOfFin hKccard).apply_symm_apply _)
            dsimp only [pfree]
            rw [hkj]
      choose enc henc_moved henc_p using hex_code
      have hinj : Function.Injective (fun S : E s ↦ enc S.1 S.2) := by
        intro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ hEq
        dsimp only at hEq
        apply Subtype.ext
        dsimp only
        have hm_eq : ∀ k : Fin h, movedSym π S₁ k = movedSym π S₂ k := fun k ↦ by
          rw [henc_moved S₁ hS₁ k, henc_moved S₂ hS₂ k, hEq]
        refine translocSeq_eq_of_movedSym_eq π hm_eq fun k ↦ ?_
        have hp₁ := henc_p S₁ hS₁ k
        have hp₂ := henc_p S₂ hS₂ k
        rw [hEq] at hp₁
        split_ifs at hp₁ hp₂ with hk
        · rw [hm_eq k] at hp₁
          exact Fin.ext (by omega)
        · exact hp₁.trans hp₂.symm
      have hcard_E : (E s).card ≤ Fintype.card Code := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective (fun S : E s ↦ enc S.1 S.2) hinj
      have hcard_Code : Fintype.card Code =
          (s ^ h * h.choose ℓ * (6 * t + 1) ^ ℓ) * m ^ (t + h) := by
        simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          card_subtype_card_eq]
        have hexp : s + (h - ℓ) = t + h := by omega
        calc m ^ s * (s ^ h * (h.choose ℓ * ((6 * t + 1) ^ ℓ * m ^ (h - ℓ))))
            = (s ^ h * h.choose ℓ * (6 * t + 1) ^ ℓ) * (m ^ s * m ^ (h - ℓ)) := by ring
          _ = (s ^ h * h.choose ℓ * (6 * t + 1) ^ ℓ) * m ^ (s + (h - ℓ)) := by rw [← pow_add]
          _ = (s ^ h * h.choose ℓ * (6 * t + 1) ^ ℓ) * m ^ (t + h) := by rw [hexp]
      have hch_le : h.choose ℓ ≤ 2 ^ (2 * t) :=
        (Nat.choose_le_two_pow h ℓ).trans (Nat.pow_le_pow_right (by norm_num) hh)
      have h6_le : (6 * t + 1) ^ ℓ ≤ (6 * t + 1) ^ (2 * t) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      calc (E s).card ≤ (s ^ h * h.choose ℓ * (6 * t + 1) ^ ℓ) * m ^ (t + h) :=
            hcard_Code ▸ hcard_E
        _ ≤ B * m ^ (t + h) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hsh_le hch_le) h6_le)
  calc (closeTranslocSeqs m t h π).card
      ≤ ((Finset.range (h + 1)).biUnion E).card := Finset.card_le_card hcov
    _ ≤ ∑ s ∈ Finset.range (h + 1), (E s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ Finset.range (h + 1), (B * m ^ (t + h)) := Finset.sum_le_sum hEach
    _ = (h + 1) * (B * m ^ (t + h)) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ (2 * t + 1) * (B * m ^ (t + h)) := Nat.mul_le_mul_right _ (by omega)
    _ = (2 * t + 1) * B * m ^ (t + h) := by ring

/-! ### 5. SID Degree Bound, Triangle Count, and Lower Bound -/

private lemma sidAdj_iff {m t : ℕ} (π σ : Equiv.Perm (Fin m)) :
    (sidConfusabilityGraph m t).Adj π σ ↔
      π ≠ σ ∧ ¬ Disjoint (sidDescendantsExact t π) (sidDescendantsExact t σ) := Iff.rfl

private lemma maxSIDCodeSize_eq (m t : ℕ) :
    maxSIDCodeSize m t = (sidConfusabilityGraph m t).indepNum := rfl

/-- Degree upper bound in the exact-$t$ SID confusability graph: every vertex has degree at most
$t! \binom{m}{t}^2 \le t! m^{2t}$. -/
theorem sidConfusabilityGraph_degree_le {m t : ℕ} (ht : t ≤ m) (π : Equiv.Perm (Fin m)) :
    (sidConfusabilityGraph m t).degree π ≤ t.factorial * (m.choose t) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hnbhd : (sidConfusabilityGraph (k + t) t).neighborFinset π ⊆
      (sidDescendantsExact t π).biUnion fun y ↦
        Finset.univ.filter fun σ : Equiv.Perm (Fin (k + t)) ↦ y ∈ sidDescendantsExact t σ := by
    intro σ hσ
    rw [SimpleGraph.mem_neighborFinset, sidAdj_iff] at hσ
    obtain ⟨y, hyπ, hyσ⟩ := Finset.not_disjoint_iff.mp hσ.2
    exact Finset.mem_biUnion.mpr ⟨y, hyπ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyσ⟩⟩
  have hpar : ∀ y ∈ sidDescendantsExact t π,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + t)) ↦ y ∈ sidDescendantsExact t σ).card =
        t.factorial * (k + t).choose t := by
    intro y hy
    obtain ⟨I, hI, rfl⟩ := mem_sidDescendantsExact_iff.mp hy
    have hsub : k = k + t - I.card := by rw [hI, Nat.add_sub_cancel]
    let x : InjSeq (k + t) k :=
      ⟨fun i ↦ delSID I π (finCongr hsub i),
        (delSID_injective I π.injective).comp (finCongr hsub).injective⟩
    have hx_eq : List.ofFn x.1 = delSIDList I π := by
      rw [delSIDList_def]
      refine List.ext_getElem (by simp [hI]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn, x, finCongr_apply, Fin.cast_mk]
    have hfilt_eq :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + t)) ↦
            delSIDList I π ∈ sidDescendantsExact t σ) = sidParents k t x := by
      rw [← hx_eq]
      rfl
    rw [hfilt_eq, card_sidParents]
  calc (sidConfusabilityGraph (k + t) t).degree π
      = ((sidConfusabilityGraph (k + t) t).neighborFinset π).card :=
        ((sidConfusabilityGraph (k + t) t).card_neighborFinset_eq_degree π).symm
    _ ≤ ((sidDescendantsExact t π).biUnion fun y ↦
          Finset.univ.filter fun σ ↦ y ∈ sidDescendantsExact t σ).card :=
        Finset.card_le_card hnbhd
    _ ≤ ∑ y ∈ sidDescendantsExact t π,
          (Finset.univ.filter fun σ ↦ y ∈ sidDescendantsExact t σ).card :=
        Finset.card_biUnion_le
    _ = ∑ _y ∈ sidDescendantsExact t π, (t.factorial * (k + t).choose t) :=
        Finset.sum_congr rfl hpar
    _ = (sidDescendantsExact t π).card * (t.factorial * (k + t).choose t) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (k + t).choose t * (t.factorial * (k + t).choose t) :=
        Nat.mul_le_mul_right _ (card_sidDescendantsExact_le t π)
    _ = t.factorial * ((k + t).choose t) ^ 2 := by ring

/-- Triangle count upper bound in $G_{m,t}^{\mathrm{SID}}$ via canonical translocation-path
encoding: $T(G_{m,t}^{\mathrm{SID}}) \le B_t m! m^{3t}$ for all $m > t$. -/
theorem sidConfusabilityGraph_card_triangles_le {t : ℕ} (ht : 1 ≤ t) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ m, t < m →
      ((sidConfusabilityGraph m t).cliqueFinset 3).card ≤ B * m.factorial * m ^ (3 * t) := by
  obtain ⟨C, hC, hclose⟩ := card_closeTranslocSeqs_le t
  refine ⟨(2 * t + 1) ^ 2 * C, Nat.mul_pos (by positivity) hC, fun m hm ↦ ?_⟩
  classical
  have htm : t ≤ m := le_of_lt hm
  have hm1 : 1 ≤ m := by omega
  have hroot : ∀ π : Equiv.Perm (Fin m),
      (Finset.univ.filter fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦
        (sidConfusabilityGraph m t).Adj π p.1 ∧
        (sidConfusabilityGraph m t).Adj p.1 p.2 ∧
        (sidConfusabilityGraph m t).Adj π p.2).card ≤
      (2 * t + 1) ^ 2 * C * m ^ (3 * t) := by
    intro π
    let Pairs := Finset.univ.filter fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦
      (sidConfusabilityGraph m t).Adj π p.1 ∧
      (sidConfusabilityGraph m t).Adj p.1 p.2 ∧
      (sidConfusabilityGraph m t).Adj π p.2
    let Target := (Finset.univ : Finset (Fin (2 * t + 1))).sigma fun h ↦
      (Finset.univ : Finset (Fin (2 * t + 1))) ×ˢ closeTranslocSeqs m t h.val π
    let pickSeq : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → List (Fin m × Fin m) :=
      fun a b ↦ (isLeast_translocSeq_length_eq_permUlamDist a b).1.choose
    have hpick_len : ∀ a b, (pickSeq a b).length = permUlamDist a b :=
      fun a b ↦ ((isLeast_translocSeq_length_eq_permUlamDist a b).1.choose_spec).1
    have hpick_eq : ∀ a b, applyTranslocSeq a (pickSeq a b) = b :=
      fun a b ↦ ((isLeast_translocSeq_length_eq_permUlamDist a b).1.choose_spec).2
    have hdist_of_adj : ∀ {a b : Equiv.Perm (Fin m)},
        (sidConfusabilityGraph m t).Adj a b → permUlamDist a b ≤ t := by
      intro a b hab
      exact (exists_common_sidDescendantExact_iff htm a b).mp
        (Finset.not_disjoint_iff.mp ((sidAdj_iff a b).mp hab).2)
    let enc : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) →
        Σ h : Fin (2 * t + 1), Fin (2 * t + 1) × (Fin h.val → Fin m × Fin m) := fun p ↦
      if hp : p ∈ Pairs then
        let hp' := (Finset.mem_filter.mp hp).2
        let S₁ := pickSeq π p.1
        let S₂ := pickSeq p.1 p.2
        have hh₁ : S₁.length ≤ t := (hpick_len π p.1).symm ▸ hdist_of_adj hp'.1
        have hh₂ : S₂.length ≤ t := (hpick_len p.1 p.2).symm ▸ hdist_of_adj hp'.2.1
        ⟨⟨S₁.length + S₂.length, by omega⟩, ⟨S₁.length, by omega⟩,
          fun i ↦ (S₁ ++ S₂)[i.val]'(by simp)⟩
      else ⟨⟨0, by omega⟩, ⟨0, by omega⟩, Fin.elim0⟩
    let dec : (Σ h : Fin (2 * t + 1), Fin (2 * t + 1) × (Fin h.val → Fin m × Fin m)) →
        Equiv.Perm (Fin m) × Equiv.Perm (Fin m) := fun ⟨_, h₁, f⟩ ↦
      (applyTranslocSeq π ((List.ofFn f).take h₁.val), applyTranslocSeq π (List.ofFn f))
    have hofFn_cat : ∀ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
        List.ofFn (fun i : Fin ((pickSeq π p.1).length + (pickSeq p.1 p.2).length) ↦
          (pickSeq π p.1 ++ pickSeq p.1 p.2)[i.val]'(by simp)) =
        pickSeq π p.1 ++ pickSeq p.1 p.2 := fun p ↦
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    have hmem : ∀ p ∈ Pairs, enc p ∈ Target := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      simp only [enc, hp, ↓reduceDIte, Target, Finset.mem_sigma, Finset.mem_univ,
        Finset.mem_product, true_and]
      rw [mem_closeTranslocSeqs_iff, hofFn_cat p, applyTranslocSeq_append,
        hpick_eq π p.1, hpick_eq p.1 p.2]
      exact hdist_of_adj hp'.2.2
    have hdec_enc : ∀ p ∈ Pairs, dec (enc p) = p := by
      intro p hp
      simp only [enc, hp, ↓reduceDIte, dec]
      rw [hofFn_cat p, List.take_left, applyTranslocSeq_append,
        hpick_eq π p.1, hpick_eq p.1 p.2]
    have hinj : Set.InjOn enc (Pairs : Set _) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      rw [← hdec_enc p₁ hp₁, ← hdec_enc p₂ hp₂, hEq]
    calc Pairs.card ≤ Target.card := Finset.card_le_card_of_injOn enc hmem hinj
      _ = ∑ h : Fin (2 * t + 1), (2 * t + 1) * (closeTranslocSeqs m t h.val π).card := by
          simp [Target]
      _ ≤ ∑ h : Fin (2 * t + 1), (2 * t + 1) * (C * m ^ (3 * t)) := by
          refine Finset.sum_le_sum fun h _ ↦ Nat.mul_le_mul_left _ ?_
          have hh : h.val ≤ 2 * t := Nat.lt_succ_iff.mp h.isLt
          exact (hclose m h.val hm1 π hh).trans
            (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hm1 (by omega)))
      _ = (2 * t + 1) ^ 2 * C * m ^ (3 * t) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  calc ((sidConfusabilityGraph m t).cliqueFinset 3).card
      ≤ ∑ π : Equiv.Perm (Fin m),
          (Finset.univ.filter fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦
            (sidConfusabilityGraph m t).Adj π p.1 ∧
            (sidConfusabilityGraph m t).Adj p.1 p.2 ∧
            (sidConfusabilityGraph m t).Adj π p.2).card :=
        card_cliqueFinset_three_le_sum_ordered (sidConfusabilityGraph m t)
    _ ≤ ∑ _π : Equiv.Perm (Fin m), ((2 * t + 1) ^ 2 * C * m ^ (3 * t)) :=
        Finset.sum_le_sum fun π _ ↦ hroot π
    _ = (2 * t + 1) ^ 2 * C * m.factorial * m ^ (3 * t) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
        ring

/-- **SID Code Size Lower Bound** (`thm:prelim-bounds`, lower bound for $M_{\mathrm{SID}}(m, t)$):
for every fixed $t \ge 1$, there exist $c > 0$ and $m_0$ such that for all $m \ge m_0$,
$c \cdot \frac{m! \log_2 m}{m^{2t}} \le M_{\mathrm{SID}}(m, t)$. -/
theorem maxSIDCodeSize_lower_asymptotic {t : ℕ} (ht : 1 ≤ t) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀,
      c * ((m.factorial : ℝ) * Real.logb 2 (m : ℝ) / (m : ℝ) ^ (2 * t)) ≤
        (maxSIDCodeSize m t : ℝ) := by
  obtain ⟨B, hB, htri⟩ := sidConfusabilityGraph_card_triangles_le ht
  have hdeg : ∀ m, t + 1 ≤ m → ∀ v : Equiv.Perm (Fin m),
      (sidConfusabilityGraph m t).degree v ≤ t.factorial * m ^ (2 * t) := by
    intro m hm v
    calc (sidConfusabilityGraph m t).degree v
        ≤ t.factorial * (m.choose t) ^ 2 := sidConfusabilityGraph_degree_le (by omega) v
      _ ≤ t.factorial * (m ^ t) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (choose_le_pow m t) 2)
      _ = t.factorial * m ^ (2 * t) := by rw [← pow_mul, mul_comm t 2]
  have htri' : ∀ m, t + 1 ≤ m →
      ((sidConfusabilityGraph m t).cliqueFinset 3).card ≤ B * m.factorial * m ^ (3 * t) :=
    fun m hm ↦ htri m (by omega)
  have hres := indepNum_lower_asymptotic_of_degree_triangle_bounds
    (fun m ↦ sidConfusabilityGraph m t) (a := 2 * t) (b := 3 * t) (A := t.factorial) (B := B)
    (m₁ := t + 1) (by omega) (by omega) (Nat.factorial_pos t) hB hdeg htri'
  simpa only [maxSIDCodeSize_eq] using hres

end Papers.arxiv_2609_37578
