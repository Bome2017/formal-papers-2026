module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Amit, "Explicit upper bounds on the
   threshold of one-dimensional long-range percolation", arXiv:2610.11872,
   https://arxiv.org/abs/2610.11872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.GraphPercolation
public import TauCeti.Probability.Independence.DisjointBlocks
public import Papers.arxiv_2610_11872.Model
public import Papers.arxiv_2610_11872.PathSegments
public import Papers.arxiv_2610_11872.MonotonePathSecondMoment

import PaperLib.Probability.Percolation.BernoulliProduct
import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Basic

/-!
# Block Renormalization and Coarse-Grained Second-Moment Bound

Coarse-grained blocks of $L$ sites on $\mathbb{Z}$, internal connectedness, inter-block link
events and probabilities, shift invariance, disjoint-block independence, and the
block second-moment bounds on $\theta(C)$ and $C_c(\sigma)$ (`\label{thm:block}`, §5 lines
793--834 of
`lr_upper_bound_arxiv.tex`).

Main declarations: `blockSites`, `isGoodBlock`, `goodBlockProb`, `blocksLinked`, `blockLinkProb`,
`shiftBond`, `lrMeasure_map_shift`, `lrMeasure_isGoodBlock_eq`, `lrMeasure_blocksLinked_eq`,
`goodBlockProb_ge_pow`, `goodBlockProb_pos`, `blockGoodInd`, `blockLinkInd`,
`iIndepFun_blockGood_blockLink`, `percolatesFromZero_block_subset_cluster_infinite`,
`theta_ge_block_second_moment`, `critC_le_of_block_second_moment`.

Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2610_11872

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Papers.arxiv_2610_11872

/-! ### Blocks, goodness, and inter-block link events -/

section BlockDefinitions

/-- Site interval $B_i = \{iL, iL + 1, \dots, (i + 1)L - 1\} \subseteq \mathbb{Z}$. -/
def blockSites (L : ℕ) (i : ℤ) : Set ℤ :=
  {x : ℤ | i * (L : ℤ) ≤ x ∧ x < (i + 1) * (L : ℤ)}

/-- Definitional expansion of `blockSites`. -/
theorem blockSites_def (L : ℕ) (i : ℤ) :
    blockSites L i = {x : ℤ | i * (L : ℤ) ≤ x ∧ x < (i + 1) * (L : ℤ)} := by rfl

/-- Membership characterization for `blockSites L i`. -/
@[simp, grind =]
theorem mem_blockSites (L : ℕ) (i x : ℤ) :
    x ∈ blockSites L i ↔ i * (L : ℤ) ≤ x ∧ x < (i + 1) * (L : ℤ) := Iff.rfl

/-- Every block of size $L \ge 1$ is nonempty. -/
theorem blockSites_nonempty {L : ℕ} (hL : 1 ≤ L) (i : ℤ) : (blockSites L i).Nonempty :=
  ⟨i * (L : ℤ), le_rfl, by have hL_pos : (0 : ℤ) < L := Int.natCast_pos.mpr hL; linarith⟩

/-- Distinct blocks $B_i$ and $B_j$ ($i \ne j$) are pairwise disjoint. -/
theorem blockSites_disjoint {L : ℕ} {i j : ℤ} (hij : i ≠ j) :
    Disjoint (blockSites L i) (blockSites L j) := Set.disjoint_left.mpr fun _ hi hj ↦ by
  rw [mem_blockSites] at hi hj
  rcases lt_or_gt_of_ne hij with h | h <;>
    have := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg L) <;> omega

private lemma mem_blockSites_zero {L : ℕ} {x : ℤ} :
    x ∈ blockSites L 0 ↔ 0 ≤ x ∧ x < L := by simp [mem_blockSites]

private lemma blockSites_finite (L : ℕ) (i : ℤ) : (blockSites L i).Finite :=
  (Finset.Ico (i * (L : ℤ)) ((i + 1) * (L : ℤ))).finite_toSet.subset
    fun _ hx ↦ by simpa [blockSites_def] using hx

private lemma finite_bondSet_of_mem {A B : Set ℤ} (hA : A.Finite) (hB : B.Finite) :
    {b : LRBond | b.1.1 ∈ A ∧ b.1.2 ∈ B}.Finite :=
  (hA.prod hB).preimage Subtype.val_injective.injOn

private lemma mem_blockSites_iff_exists_fin (L : ℕ) (k x : ℤ) :
    x ∈ blockSites L k ↔ ∃ u : Fin L, k * (L : ℤ) + u.1 = x := by
  rw [mem_blockSites]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨(x - k * (L : ℤ)).toNat,
      Int.toNat_lt (sub_nonneg.mpr h1) |>.mpr (by linarith)⟩, by
    have := Int.toNat_of_nonneg (sub_nonneg.mpr h1); linarith⟩, fun ⟨u, hu⟩ ↦ by
    have : (u.1 : ℤ) < L := Int.ofNat_lt.mpr u.isLt; exact ⟨by linarith, by linarith⟩⟩

/-- Predicate that block $B_i$ is internally connected within `lrOpenGraph ω`. -/
def isGoodBlock (ω : LRBond → Bool) (L : ℕ) (i : ℤ) : Prop :=
  ((lrOpenGraph ω).induce (blockSites L i)).Connected

/-- Definitional expansion of `isGoodBlock`. -/
theorem isGoodBlock_def (ω : LRBond → Bool) (L : ℕ) (i : ℤ) :
    isGoodBlock ω L i ↔ ((lrOpenGraph ω).induce (blockSites L i)).Connected := Iff.rfl

/-- Every block of size $L = 1$ is good. -/
@[simp]
theorem isGoodBlock_one (ω : LRBond → Bool) (i : ℤ) : isGoodBlock ω 1 i := by
  rw [isGoodBlock_def, SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨⟨i, by simp [mem_blockSites]⟩⟩⟩
  have hu := (mem_blockSites 1 i u.1).mp u.2; have hv := (mem_blockSites 1 i v.1).mp v.2
  rw [show u = v from Subtype.ext (by omega)]

/-- Internal bonds whose endpoints both belong to block $B_i$. -/
def blockInternalBonds (L : ℕ) (i : ℤ) : Set LRBond :=
  {b : LRBond | b.1.1 ∈ blockSites L i ∧ b.1.2 ∈ blockSites L i}

/-- Definitional expansion of `blockInternalBonds`. -/
theorem blockInternalBonds_def (L : ℕ) (i : ℤ) :
    blockInternalBonds L i =
      {b : LRBond | b.1.1 ∈ blockSites L i ∧ b.1.2 ∈ blockSites L i} := by rfl

/-- Membership characterization for `blockInternalBonds`. -/
@[simp, grind =]
theorem mem_blockInternalBonds (L : ℕ) (i : ℤ) (b : LRBond) :
    b ∈ blockInternalBonds L i ↔ b.1.1 ∈ blockSites L i ∧ b.1.2 ∈ blockSites L i := Iff.rfl

private lemma isGoodBlock_iff_of_eq_on_internal {L : ℕ} {i : ℤ} {ω₁ ω₂ : LRBond → Bool}
    (hω : ∀ b ∈ blockInternalBonds L i, ω₁ b = ω₂ b) :
    isGoodBlock ω₁ L i ↔ isGoodBlock ω₂ L i := by
  suffices (lrOpenGraph ω₁).induce (blockSites L i) =
      (lrOpenGraph ω₂).induce (blockSites L i) by rw [isGoodBlock_def, isGoodBlock_def, this]
  ext u v; change bondOpen ω₁ u.1 v.1 ↔ bondOpen ω₂ u.1 v.1
  by_cases huv : u.1 = v.1
  · simp [huv]
  · have hb : mkBond u.1 v.1 huv ∈ blockInternalBonds L i := ⟨by
      rw [mkBond_def]; rcases min_cases u.1 v.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, u.2, v.2], by
      rw [mkBond_def]; rcases max_cases u.1 v.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, u.2, v.2]⟩
    simp only [bondOpen_iff_mem _ huv, hω _ hb]

private lemma measurable_blockSigma_of_factors {S : Set LRBond} (hS : S.Finite)
    {γ : Type*} [MeasurableSpace γ] {f : (LRBond → Bool) → γ}
    (hfac : ∀ ω₁ ω₂, (∀ b ∈ S, ω₁ b = ω₂ b) → f ω₁ = f ω₂) :
    Measurable[TauCeti.Probability.blockSigma (fun b ω ↦ ω b) S] f := by
  classical
  have : Finite S := hS.to_subtype
  let Z : LRBond → (LRBond → Bool) → Bool := fun b ω ↦ ω b
  let g : (S → Bool) → γ := fun η ↦ f (fun b ↦ if hb : b ∈ S then η ⟨b, hb⟩ else false)
  rw [show f = g ∘ S.domRestrict from funext fun ω ↦
    hfac ω (fun b ↦ if hb : b ∈ S then S.domRestrict ω ⟨b, hb⟩ else false)
      fun _ hb ↦ by simp [hb]]
  exact Measurable.comp
    (fun _ _ ↦ by rw [ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial)
    (Measurable.of_comap_le (TauCeti.Probability.blockSigma_eq_comap_restrict Z S).ge)

private lemma measurable_blockSigma_decide_isGoodBlock (L : ℕ) (i : ℤ) :
    Measurable[TauCeti.Probability.blockSigma (fun (b : LRBond) (ω : LRBond → Bool) ↦ ω b)
      (blockInternalBonds L i)]
      (fun ω ↦ @decide (isGoodBlock ω L i) (Classical.propDecidable _)) :=
  measurable_blockSigma_of_factors
    (finite_bondSet_of_mem (blockSites_finite L i) (blockSites_finite L i))
    fun ω₁ ω₂ hω ↦ by simp only [decide_eq_decide]; exact isGoodBlock_iff_of_eq_on_internal hω

/-- For every $L \in \mathbb{N}$ and $i \in \mathbb{Z}$, `{ω | isGoodBlock ω L i}` is
measurable. -/
theorem measurableSet_isGoodBlock (L : ℕ) (i : ℤ) :
    MeasurableSet {ω : LRBond → Bool | isGoodBlock ω L i} := by
  convert (measurableSet_singleton true).preimage
    ((measurable_blockSigma_decide_isGoodBlock L i).mono
      (TauCeti.Probability.blockSigma_le _ fun b _ ↦ measurable_pi_apply b) le_rfl) using 1
  ext ω; simp

/-- Probability $g_L = \mathbb{P}(B_0 \text{ is good})$ under `lrMeasure σ C`. -/
noncomputable def goodBlockProb (σ C : ℝ) (L : ℕ) : ℝ :=
  (lrMeasure σ C).real {ω | isGoodBlock ω L 0}

/-- Definitional expansion of `goodBlockProb`. -/
theorem goodBlockProb_def (σ C : ℝ) (L : ℕ) :
    goodBlockProb σ C L = (lrMeasure σ C).real {ω | isGoodBlock ω L 0} := by rfl

/-- Nonnegativity of `goodBlockProb σ C L`. -/
theorem goodBlockProb_nonneg (σ C : ℝ) (L : ℕ) : 0 ≤ goodBlockProb σ C L := measureReal_nonneg

/-- Upper bound `goodBlockProb σ C L ≤ 1`. -/
theorem goodBlockProb_le_one (σ C : ℝ) (L : ℕ) : goodBlockProb σ C L ≤ 1 := measureReal_le_one

/-- For $L = 1$, every block is trivially connected so $g_1 = 1$. -/
@[simp]
theorem goodBlockProb_one (σ C : ℝ) : goodBlockProb σ C 1 = 1 := by
  rw [goodBlockProb_def]; simp [measureReal_def]

/-- Predicate that blocks $B_i$ and $B_j$ are linked by at least one open bond. -/
def blocksLinked (ω : LRBond → Bool) (L : ℕ) (i j : ℤ) : Prop :=
  ∃ x ∈ blockSites L i, ∃ y ∈ blockSites L j, bondOpen ω x y

/-- Definitional expansion of `blocksLinked`. -/
theorem blocksLinked_def (ω : LRBond → Bool) (L : ℕ) (i j : ℤ) :
    blocksLinked ω L i j ↔ ∃ x ∈ blockSites L i, ∃ y ∈ blockSites L j, bondOpen ω x y := Iff.rfl

/-- For every $L \in \mathbb{N}$ and $i, j \in \mathbb{Z}$, `{ω | blocksLinked ω L i j}` is
measurable. -/
theorem measurableSet_blocksLinked (L : ℕ) (i j : ℤ) :
    MeasurableSet {ω : LRBond → Bool | blocksLinked ω L i j} := by
  rw [show {ω : LRBond → Bool | blocksLinked ω L i j} =
      ⋃ x ∈ Finset.Ico (i * (L : ℤ)) ((i + 1) * (L : ℤ)),
        ⋃ y ∈ Finset.Ico (j * (L : ℤ)) ((j + 1) * (L : ℤ)),
          {ω : LRBond → Bool | bondOpen ω x y} by
    ext ω; simp only [Set.mem_ofPred_eq, blocksLinked_def, mem_blockSites, Set.mem_iUnion,
      Finset.mem_Ico, exists_prop]]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_bondOpen _ _

/-- Positivity of the site-pair distance $rL + y - x$ for $x, y \in \mathrm{Fin}\,L$ and
$r \in \mathbb{N}^+$. -/
theorem blockPairDist_pos (L : ℕ) (r : ℕ+) (x y : Fin L) : 0 < (r : ℕ) * L + y.1 - x.1 := by
  have := x.isLt; have := Nat.le_mul_of_pos_left L r.pos; omega

/-- Probability $p^{(L)}_r = 1 - \prod_{x \in B_0,\, y \in B_r} (1 - p_{y - x})$ that two blocks
at distance $r \ge 1$ are linked. -/
noncomputable def blockLinkProb (σ C : ℝ) (L : ℕ) (r : ℕ+) : ℝ :=
  1 - ∏ x : Fin L, ∏ y : Fin L,
    (1 - lrProb σ C ⟨(r : ℕ) * L + y.1 - x.1, blockPairDist_pos L r x y⟩)

/-- Definitional expansion of `blockLinkProb`. -/
theorem blockLinkProb_def (σ C : ℝ) (L : ℕ) (r : ℕ+) :
    blockLinkProb σ C L r = 1 - ∏ x : Fin L, ∏ y : Fin L,
      (1 - lrProb σ C ⟨(r : ℕ) * L + y.1 - x.1, blockPairDist_pos L r x y⟩) := by rfl

/-- For blocks of size $L = 1$, `blockLinkProb` reduces to `lrProb`. -/
@[simp]
theorem blockLinkProb_one (σ C : ℝ) (r : ℕ+) : blockLinkProb σ C 1 r = lrProb σ C r := by
  rw [blockLinkProb_def, Fin.prod_univ_one, Fin.prod_univ_one,
    show (⟨(r : ℕ) * 1 + (0 : Fin 1).1 - (0 : Fin 1).1,
      blockPairDist_pos 1 r 0 0⟩ : ℕ+) = r from PNat.eq (by simp)]
  ring

private lemma fin_prod_lt_one {L : ℕ} {f : Fin L → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    {x₀ : Fin L} (hlt : f x₀ < 1) : ∏ x : Fin L, f x < 1 := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ x₀)]
  exact (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun x _ ↦ h0 x) fun x _ ↦ h1 x) (h0 x₀)).trans_lt (by linarith)

/-- Nonnegativity of `blockLinkProb σ C L r` for $\sigma \ge 0$ and $0 \le C \le 1$. -/
theorem blockLinkProb_nonneg {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (L : ℕ) (r : ℕ+) : 0 ≤ blockLinkProb σ C L r :=
  sub_nonneg.mpr <| Finset.prod_le_one₀
    (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (lrProb_le_one hσ hC0 hC1 _))
    fun _ _ ↦ Finset.prod_le_one₀ (fun _ _ ↦ sub_nonneg.mpr (lrProb_le_one hσ hC0 hC1 _))
      fun _ _ ↦ sub_le_self 1 (lrProb_nonneg hC0 _)

/-- Upper bound `blockLinkProb σ C L r ≤ 1` for $\sigma \ge 0$ and $0 \le C \le 1$. -/
theorem blockLinkProb_le_one {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (L : ℕ) (r : ℕ+) : blockLinkProb σ C L r ≤ 1 :=
  sub_le_self _ <| Finset.prod_nonneg fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (lrProb_le_one hσ hC0 hC1 _)

/-- Strict positivity of `blockLinkProb σ C L r` for $\sigma > 0$, $0 < C \le 1$, $L \ge 1$. -/
theorem blockLinkProb_pos {σ C : ℝ} (hσ : 0 < σ) (hC0 : 0 < C) (hC1 : C ≤ 1)
    {L : ℕ} (hL : 1 ≤ L) (r : ℕ+) : 0 < blockLinkProb σ C L r := by
  let d : Fin L → Fin L → ℕ+ := fun x y ↦ ⟨(r : ℕ) * L + y.1 - x.1, blockPairDist_pos L r x y⟩
  change 0 < 1 - ∏ x : Fin L, ∏ y : Fin L, (1 - lrProb σ C (d x y))
  rw [sub_pos]
  have hf0 : ∀ x y, 0 ≤ 1 - lrProb σ C (d x y) :=
    fun _ _ ↦ sub_nonneg.mpr (lrProb_le_one hσ.le hC0.le hC1 _)
  have hf1 : ∀ x y, 1 - lrProb σ C (d x y) ≤ 1 := fun _ _ ↦ sub_le_self 1 (lrProb_nonneg hC0.le _)
  have hpos0 : 0 < lrProb σ C (d ⟨0, hL⟩ ⟨0, hL⟩) := by
    rw [lrProb_def]; exact div_pos hC0 (Real.rpow_pos_of_pos (by exact_mod_cast (d _ _).pos) _)
  exact fin_prod_lt_one (fun x ↦ Finset.prod_nonneg fun y _ ↦ hf0 x y)
    (fun x ↦ Finset.prod_le_one₀ (fun y _ ↦ hf0 x y) fun y _ ↦ hf1 x y)
    (fin_prod_lt_one (hf0 ⟨0, hL⟩) (hf1 ⟨0, hL⟩) (sub_lt_self 1 hpos0))

end BlockDefinitions

/-! ### Translation invariance and exact block probabilities -/

section TranslationAndExactProbabilities

/-- Translation equivalence on `LRBond` shifting both endpoints by $m \in \mathbb{Z}$. -/
def shiftBond (m : ℤ) : LRBond ≃ LRBond where
  toFun b := ⟨(b.1.1 + m, b.1.2 + m), by have := b.2; omega⟩
  invFun b := ⟨(b.1.1 - m, b.1.2 - m), by have := b.2; omega⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp

/-- Pointwise evaluation of `shiftBond`. -/
theorem shiftBond_apply (m : ℤ) (b : LRBond) :
    shiftBond m b = ⟨(b.1.1 + m, b.1.2 + m), by have := b.2; omega⟩ := by rfl

/-- Pointwise evaluation of `(shiftBond m).symm`. -/
theorem shiftBond_symm_apply (m : ℤ) (b : LRBond) :
    (shiftBond m).symm b = ⟨(b.1.1 - m, b.1.2 - m), by have := b.2; omega⟩ := by rfl

/-- Underlying endpoint pair of `shiftBond m b`. -/
@[simp, grind =]
theorem shiftBond_coe (m : ℤ) (b : LRBond) : (shiftBond m b).1 = (b.1.1 + m, b.1.2 + m) := by rfl

/-- Shifting a canonical bond preserves its length. -/
@[simp, grind =]
theorem lrBondLen_shiftBond (m : ℤ) (b : LRBond) : lrBondLen (shiftBond m b) = lrBondLen b := by
  apply PNat.eq; rw [← Int.natCast_inj, lrBondLen_coe, lrBondLen_coe, shiftBond_coe]; dsimp; omega

/-- Pushing `lrMeasure σ C` forward along `shiftBond m` leaves `lrMeasure σ C` invariant. -/
theorem lrMeasure_map_shift (σ C : ℝ) (m : ℤ) :
    (lrMeasure σ C).map (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (shiftBond m)) =
      lrMeasure σ C := by
  rw [lrMeasure_def]
  simpa only [lrBondLen_shiftBond] using ProbabilityTheory.map_piCongrLeft_bernoulliProdMeasure
    (fun b : LRBond ↦ lrUnitProb σ C (lrBondLen b)) (shiftBond m)

private lemma bondOpen_piCongrLeft_shiftBond {m : ℤ} {ω : LRBond → Bool} {x y : ℤ} :
    bondOpen (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (shiftBond (-m)) ω) x y ↔
      bondOpen ω (x + m) (y + m) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hxy' : x + m ≠ y + m := by omega
    have hshift : shiftBond m (mkBond x y hxy) = mkBond (x + m) (y + m) hxy' := by
      rcases lt_or_gt_of_ne hxy with h | h <;>
        [rw [mkBond_of_lt h, mkBond_of_lt (by omega : x + m < y + m)];
         rw [mkBond_of_gt h, mkBond_of_gt (by omega : y + m < x + m)]] <;> rw [shiftBond_apply]
    have hback : shiftBond (-m) (shiftBond m (mkBond x y hxy)) = mkBond x y hxy := by
      ext <;> simp [shiftBond_apply]
    have hcoord := MeasurableEquiv.piCongrLeft_apply_apply (shiftBond (-m))
      (β := fun _ ↦ Bool) ω (shiftBond m (mkBond x y hxy))
    rw [hback] at hcoord; rw [bondOpen_iff_mem _ hxy, bondOpen_iff_mem _ hxy', hcoord, hshift]

/-- Translation invariance of block goodness probability across all blocks $B_i$. -/
theorem lrMeasure_isGoodBlock_eq (σ C : ℝ) (L : ℕ) (i : ℤ) :
    (lrMeasure σ C).real {ω | isGoodBlock ω L i} = goodBlockProb σ C L := by
  let m : ℤ := i * (L : ℤ)
  let Φ : (LRBond → Bool) ≃ᵐ (LRBond → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (shiftBond (-m))
  have hshift_mem : ∀ x : ℤ, x ∈ blockSites L 0 ↔ x + m ∈ blockSites L i := fun x ↦ by
    simp only [mem_blockSites, zero_mul, zero_add, one_mul, m]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hequiv : ∀ ω : LRBond → Bool, isGoodBlock (Φ ω) L 0 ↔ isGoodBlock ω L i := fun ω ↦ by
    rw [isGoodBlock_def, isGoodBlock_def, SimpleGraph.connected_iff, SimpleGraph.connected_iff]
    let f0 : blockSites L 0 → blockSites L i := fun x ↦ ⟨x.1 + m, (hshift_mem x.1).mp x.2⟩
    let g0 : blockSites L i → blockSites L 0 :=
      fun y ↦ ⟨y.1 - m, (hshift_mem (y.1 - m)).mpr (by simp [y.2])⟩
    refine ⟨fun ⟨hc0, ⟨x0⟩⟩ ↦ ⟨fun u v ↦ ?_, ⟨f0 x0⟩⟩, fun ⟨hci, ⟨y0⟩⟩ ↦ ⟨fun u v ↦ ?_, ⟨g0 y0⟩⟩⟩
    · obtain ⟨w⟩ := hc0 (g0 u) (g0 v)
      exact ⟨(w.map ⟨f0, fun huv ↦ bondOpen_piCongrLeft_shiftBond.mp huv⟩).copy
        (Subtype.ext (by change (f0 (g0 u)).1 = u.1; simp [f0, g0]))
        (Subtype.ext (by change (f0 (g0 v)).1 = v.1; simp [f0, g0]))⟩
    · obtain ⟨w⟩ := hci (f0 u) (f0 v)
      exact ⟨(w.map ⟨g0, fun {a b} hab ↦ by
          change bondOpen (Φ ω) (a.1 - m) (b.1 - m)
          exact bondOpen_piCongrLeft_shiftBond.mpr (by simpa using hab)⟩).copy
        (Subtype.ext (by change (g0 (f0 u)).1 = u.1; simp [f0, g0]))
        (Subtype.ext (by change (g0 (f0 v)).1 = v.1; simp [f0, g0]))⟩
  rw [goodBlockProb_def, show {ω : LRBond → Bool | isGoodBlock ω L i} =
      Φ ⁻¹' {ω : LRBond → Bool | isGoodBlock ω L 0} from by ext ω; exact (hequiv ω).symm,
    measureReal_def, ← Measure.map_apply Φ.measurable (measurableSet_isGoodBlock L 0),
    lrMeasure_map_shift σ C (-m), ← measureReal_def]

/-- Exact probability that blocks $B_i$ and $B_j$ ($i < j$) are linked under `lrMeasure σ C`. -/
theorem lrMeasure_blocksLinked_eq {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (L : ℕ) {i j : ℤ} (hij : i < j) :
    (lrMeasure σ C).real {ω | blocksLinked ω L i j} =
      blockLinkProb σ C L ⟨(j - i).toNat, Int.lt_toNat.mpr (sub_pos.mpr hij)⟩ := by
  classical
  let r : ℕ+ := ⟨(j - i).toNat, Int.lt_toNat.mpr (sub_pos.mpr hij)⟩
  let d : Fin L → Fin L → ℕ+ := fun u v ↦ ⟨(r : ℕ) * L + v.1 - u.1, blockPairDist_pos L r u v⟩
  have hxy_lt : ∀ u v : Fin L, i * (L : ℤ) + u.1 < j * (L : ℤ) + v.1 := fun u v ↦ by
    have := mul_le_mul_of_nonneg_right hij (Int.natCast_nonneg L)
    have := Int.ofNat_lt.mpr u.isLt; have := Int.natCast_nonneg v.1; linarith
  let b : Fin L × Fin L → LRBond :=
    fun p ↦ ⟨(i * (L : ℤ) + p.1.1, j * (L : ℤ) + p.2.1), hxy_lt p.1 p.2⟩
  have hb_inj : Function.Injective b := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h ↦
    have h1 : (u₁.1 : ℤ) = u₂.1 := by
      have := congrArg (fun e : LRBond ↦ e.1.1) h; dsimp only [b] at this; linarith
    have h2 : (v₁.1 : ℤ) = v₂.1 := by
      have := congrArg (fun e : LRBond ↦ e.1.2) h; dsimp only [b] at this; linarith
    Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2))
  have hlen : ∀ u v : Fin L, lrBondLen (b (u, v)) = d u v := fun u v ↦ PNat.eq (by
    rw [← Int.natCast_inj, lrBondLen_coe, PNat.mk_coe, Int.ofNat_sub
      (le_trans u.isLt.le (le_trans (Nat.le_mul_of_pos_left L r.pos) (Nat.le_add_right _ _)))]
    have hr_int : ((r : ℕ) : ℤ) = j - i := Int.toNat_of_nonneg (sub_nonneg.mpr hij.le)
    dsimp only [b]; push_cast; rw [hr_int]; ring)
  have hcompl : {ω : LRBond → Bool | blocksLinked ω L i j}ᶜ =
      ⋂ e ∈ (Finset.univ.image b), (fun ω : LRBond → Bool ↦ ω e) ⁻¹' ({false} : Set Bool) := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, blocksLinked_def,
      mem_blockSites_iff_exists_fin, not_exists, not_and, Set.mem_iInter, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_singleton_iff, forall_exists_index,
      forall_apply_eq_imp_iff]
    refine ⟨fun h p ↦ Bool.eq_false_iff.mpr ((bondOpen_of_lt (hxy_lt p.1 p.2)).not.mp (h _ _)),
      fun h u v hxy ↦ ?_⟩
    rw [bondOpen_of_lt (hxy_lt u v)] at hxy
    have hbf : ω (b (u, v)) = false := h (u, v)
    change ω (b (u, v)) = true at hxy; rw [hxy] at hbf; cases hbf
  have hmeas_compl : lrMeasure σ C {ω | blocksLinked ω L i j}ᶜ =
      ∏ p : Fin L × Fin L, ENNReal.ofReal (1 - lrProb σ C (lrBondLen (b p))) := by
    rw [hcompl, lrMeasure_def, (iIndepFun_eval_bernoulliProdMeasure
      (fun e ↦ lrUnitProb σ C (lrBondLen e))).measure_inter_preimage_eq_mul (Finset.univ.image b)
      (sets := fun _ ↦ ({false} : Set Bool)) (fun _ _ ↦ measurableSet_singleton false),
      Finset.prod_image (fun _ _ _ _ h ↦ hb_inj h)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    change bernoulliProdMeasure (fun e ↦ lrUnitProb σ C (lrBondLen e)) {ω | ω (b p) = false} = _
    rw [bernoulliProdMeasure_eval_false, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq, lrUnitProb_coe hσ hC0 hC1]
  have hreal_compl : (lrMeasure σ C).real {ω | blocksLinked ω L i j}ᶜ =
      ∏ x : Fin L, ∏ y : Fin L, (1 - lrProb σ C (d x y)) := by
    rw [measureReal_def, hmeas_compl, ENNReal.toReal_prod, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun y _ ↦ ?_
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (lrProb_le_one hσ hC0 hC1 _)), hlen x y]
  have hreal_eq : (lrMeasure σ C).real {ω | blocksLinked ω L i j} =
      1 - (lrMeasure σ C).real {ω | blocksLinked ω L i j}ᶜ := by
    rw [measureReal_compl (measurableSet_blocksLinked L i j),
      show (lrMeasure σ C).real Set.univ = 1 from by simp [measureReal_def], sub_sub_cancel]
  exact hreal_eq.trans ((congrArg (1 - ·) hreal_compl).trans (blockLinkProb_def σ C L r).symm)

end TranslationAndExactProbabilities

/-! ### Nearest-neighbor lower bound on `goodBlockProb` -/

section GoodBlockLowerBound

/-- Nearest-neighbor lower bound $g_L \ge C^{L - 1}$ for $\sigma \ge 0$, $0 \le C \le 1$,
$L \ge 1$. -/
theorem goodBlockProb_ge_pow {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    {L : ℕ} (hL : 1 ≤ L) : C ^ (L - 1) ≤ goodBlockProb σ C L := by
  let b : Fin (L - 1) → LRBond := fun k ↦ ⟨(k.1, k.1 + 1), by omega⟩
  have hb_inj : Function.Injective b := fun j k hjk ↦ Fin.ext
    (by have := congrArg (fun e : LRBond ↦ e.1.1) hjk; simp only [b] at this; omega)
  have hlen : ∀ k : Fin (L - 1), lrBondLen (b k) = 1 :=
    fun k ↦ PNat.eq (by rw [← Int.natCast_inj, lrBondLen_coe]; simp [b])
  have hmem0 : ∀ k : ℕ, k < L → (k : ℤ) ∈ blockSites L 0 :=
    fun k hk ↦ mem_blockSites_zero.mpr ⟨by omega, by exact_mod_cast hk⟩
  have hsub : {ω : LRBond → Bool | ∀ k : Fin (L - 1), ω (b k) = true} ⊆
      {ω : LRBond → Bool | isGoodBlock ω L 0} := fun ω hω ↦ by
    have hreach : ∀ m : ℕ, (hm : m < L) →
        ((lrOpenGraph ω).induce (blockSites L 0)).Reachable ⟨0, hmem0 0 hL⟩ ⟨m, hmem0 m hm⟩ := by
      intro m; induction m with
      | zero => exact fun _ ↦ SimpleGraph.Reachable.refl _
      | succ m ih =>
        refine fun hm ↦ (ih (Nat.lt_of_succ_lt hm)).trans (SimpleGraph.Adj.reachable ?_)
        change bondOpen ω m (m + 1 : ℕ)
        rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; rfl, bondOpen_of_lt (by omega)]
        exact hω ⟨m, by omega⟩
    change isGoodBlock ω L 0; rw [isGoodBlock_def, SimpleGraph.connected_iff]
    refine ⟨fun u v ↦ ?_, ⟨⟨0, hmem0 0 hL⟩⟩⟩
    obtain ⟨u', hu'⟩ := (mem_blockSites_iff_exists_fin L 0 u.1).mp u.2
    obtain ⟨v', hv'⟩ := (mem_blockSites_iff_exists_fin L 0 v.1).mp v.2
    have hu_eq : (⟨u'.1, hmem0 u'.1 u'.isLt⟩ : blockSites L 0) = u := Subtype.ext (by linarith)
    have hv_eq : (⟨v'.1, hmem0 v'.1 v'.isLt⟩ : blockSites L 0) = v := Subtype.ext (by linarith)
    exact (hu_eq ▸ hreach u'.1 u'.isLt).symm.trans (hv_eq ▸ hreach v'.1 v'.isLt)
  have hmeas_nn :
      lrMeasure σ C {ω | ∀ k : Fin (L - 1), ω (b k) = true} = ENNReal.ofReal (C ^ (L - 1)) := by
    rw [lrMeasure_forall_bond_open σ C b hb_inj]
    simp_rw [hlen, lrUnitProb_coe hσ hC0 hC1, lrProb_one, Finset.prod_const, Finset.card_fin,
      ENNReal.ofReal_pow hC0]
  rw [goodBlockProb_def, ← show (lrMeasure σ C).real {ω | ∀ k : Fin (L - 1), ω (b k) = true} =
      C ^ (L - 1) from by
    rw [measureReal_def, hmeas_nn, ENNReal.toReal_ofReal (pow_nonneg hC0 _)]]
  exact measureReal_mono hsub

/-- Positivity of `goodBlockProb σ C L` for $\sigma \ge 0$, $0 < C \le 1$, and $L \ge 1$. -/
theorem goodBlockProb_pos {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 < C) (hC1 : C ≤ 1)
    {L : ℕ} (hL : 1 ≤ L) : 0 < goodBlockProb σ C L :=
  lt_of_lt_of_le (pow_pos hC0 (L - 1)) (goodBlockProb_ge_pow hσ hC0.le hC1 hL)

end GoodBlockLowerBound

/-! ### Disjoint-block independence and coarse-grained second-moment bound -/

section DisjointBlockIndependenceAndTheorem

/-- Boolean indicator of whether block $B_i$ ($i \in \mathbb{N}$) is good. -/
noncomputable def blockGoodInd (L : ℕ) (i : ℕ) (ω : LRBond → Bool) : Bool :=
  @decide (isGoodBlock ω L i) (Classical.propDecidable _)

/-- Definitional expansion of `blockGoodInd`. -/
theorem blockGoodInd_def (L : ℕ) (i : ℕ) (ω : LRBond → Bool) :
    blockGoodInd L i ω = @decide (isGoodBlock ω L i) (Classical.propDecidable _) := by rfl

/-- Characterization of when `blockGoodInd L i ω` is `true`. -/
@[simp, grind =]
theorem blockGoodInd_eq_true (L : ℕ) (i : ℕ) (ω : LRBond → Bool) :
    blockGoodInd L i ω = true ↔ isGoodBlock ω L i :=
  blockGoodInd_def L i ω ▸ @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Boolean indicator of whether blocks $B_{e_1}$ and $B_{e_2}$ are linked. -/
noncomputable def blockLinkInd (L : ℕ) (e : NatBond) (ω : LRBond → Bool) : Bool :=
  @decide (blocksLinked ω L e.1.1 e.1.2) (Classical.propDecidable _)

/-- Definitional expansion of `blockLinkInd`. -/
theorem blockLinkInd_def (L : ℕ) (e : NatBond) (ω : LRBond → Bool) :
    blockLinkInd L e ω =
      @decide (blocksLinked ω L e.1.1 e.1.2) (Classical.propDecidable _) := by rfl

/-- Characterization of when `blockLinkInd L e ω` is `true`. -/
@[simp, grind =]
theorem blockLinkInd_eq_true (L : ℕ) (e : NatBond) (ω : LRBond → Bool) :
    blockLinkInd L e ω = true ↔ blocksLinked ω L e.1.1 e.1.2 :=
  blockLinkInd_def L e ω ▸ @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Bonds connecting a site in $B_{e_1}$ to a site in $B_{e_2}$ for $e = (e_1, e_2)$. -/
def blockBetweenBonds (L : ℕ) (e : NatBond) : Set LRBond :=
  {b : LRBond | b.1.1 ∈ blockSites L e.1.1 ∧ b.1.2 ∈ blockSites L e.1.2}

/-- Definitional expansion of `blockBetweenBonds`. -/
theorem blockBetweenBonds_def (L : ℕ) (e : NatBond) :
    blockBetweenBonds L e =
      {b : LRBond | b.1.1 ∈ blockSites L e.1.1 ∧ b.1.2 ∈ blockSites L e.1.2} := by rfl

/-- Membership characterization for `blockBetweenBonds`. -/
@[simp, grind =]
theorem mem_blockBetweenBonds (L : ℕ) (e : NatBond) (b : LRBond) :
    b ∈ blockBetweenBonds L e ↔
      b.1.1 ∈ blockSites L e.1.1 ∧ b.1.2 ∈ blockSites L e.1.2 := Iff.rfl

/-- The bond index sets `blockInternalBonds L i` and `blockBetweenBonds L e` across
$\mathbb{N} \oplus \mathrm{NatBond}$ are pairwise disjoint. -/
theorem pairwise_disjoint_blockBonds (L : ℕ) :
    Pairwise fun z₁ z₂ : ℕ ⊕ NatBond ↦ Disjoint
      (Sum.elim (fun i : ℕ ↦ blockInternalBonds L i) (blockBetweenBonds L) z₁)
      (Sum.elim (fun i : ℕ ↦ blockInternalBonds L i) (blockBetweenBonds L) z₂) := by
  have hd : ∀ {a b : ℤ} {x : ℤ}, x ∈ blockSites L a → x ∈ blockSites L b → a = b :=
    fun ha hb ↦ by_contra fun h ↦ Set.disjoint_left.mp (blockSites_disjoint h) ha hb
  have h_mx : ∀ {i : ℕ} {e : NatBond},
      Disjoint (blockInternalBonds L i) (blockBetweenBonds L e) := fun {_ e} ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      e.2.ne (Int.ofNat.inj ((hd h₁.1 h₂.1).symm.trans (hd h₁.2 h₂.2)))
  rintro (i₁ | e₁) (i₂ | e₂) hne
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (congrArg Sum.inl (Int.ofNat.inj (hd h₁.1 h₂.1)))
  · exact h_mx
  · exact h_mx.symm
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (congrArg Sum.inr
      (Subtype.ext (Prod.ext (Int.ofNat.inj (hd h₁.1 h₂.1)) (Int.ofNat.inj (hd h₁.2 h₂.2)))))

/-- `blockGoodInd L i` is measurable with respect to the internal-bond $\sigma$-algebra of
$B_i$. -/
theorem measurable_blockSigma_blockGoodInd (L : ℕ) (i : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun (b : LRBond) (ω : LRBond → Bool) ↦ ω b)
      (blockInternalBonds L i)] (blockGoodInd L i) :=
  funext (blockGoodInd_def L i) ▸ measurable_blockSigma_decide_isGoodBlock L i

/-- `blockLinkInd L e` is measurable with respect to the between-block bond $\sigma$-algebra for
$e$. -/
theorem measurable_blockSigma_blockLinkInd (L : ℕ) (e : NatBond) :
    Measurable[TauCeti.Probability.blockSigma (fun (b : LRBond) (ω : LRBond → Bool) ↦ ω b)
      (blockBetweenBonds L e)] (blockLinkInd L e) := by
  refine measurable_blockSigma_of_factors
    (finite_bondSet_of_mem (blockSites_finite L e.1.1) (blockSites_finite L e.1.2))
    fun ω₁ ω₂ hω ↦ ?_
  rw [blockLinkInd_def, blockLinkInd_def]; simp only [decide_eq_decide, blocksLinked_def]
  refine exists_congr fun x ↦ and_congr_right fun hx ↦
    exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
  have hxy : x < y := by
    rw [mem_blockSites] at hx hy
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast e.2 : (e.1.1 : ℤ) + 1 ≤ e.1.2)
      (Int.natCast_nonneg L)
    linarith
  rw [bondOpen_of_lt hxy, bondOpen_of_lt hxy, hω ⟨(x, y), hxy⟩ ⟨hx, hy⟩]

/-- Mutual independence of the block-goodness and inter-block-link indicators under
`lrMeasure σ C`. -/
theorem iIndepFun_blockGood_blockLink (σ C : ℝ) (L : ℕ) :
    iIndepFun (Sum.elim (blockGoodInd L) (blockLinkInd L)) (lrMeasure σ C) :=
  PaperLib.ProbabilityTheory.iIndepFun_of_measurable_blockSigma
    (lrMeasure_def σ C ▸ iIndepFun_eval_bernoulliProdMeasure _)
    (fun b ↦ measurable_pi_apply b) (pairwise_disjoint_blockBonds L)
    (Sum.rec (measurable_blockSigma_blockGoodInd L) (measurable_blockSigma_blockLinkInd L))

private lemma reachable_within_goodBlock {ω : LRBond → Bool} {L : ℕ} {i : ℤ}
    (hgood : isGoodBlock ω L i) {u v : ℤ} (hu : u ∈ blockSites L i) (hv : v ∈ blockSites L i) :
    (lrOpenGraph ω).Reachable u v := by
  obtain ⟨w⟩ := (isGoodBlock_def ω L i |>.mp hgood).preconnected ⟨u, hu⟩ ⟨v, hv⟩
  exact ⟨w.map (SimpleGraph.Embedding.induce (blockSites L i)).toHom⟩

/-- If block percolation from $0$ occurs on blocks of size $L \ge 1$, then `cluster ω 0` is
infinite. -/
theorem percolatesFromZero_block_subset_cluster_infinite {L : ℕ} (hL : 1 ≤ L) :
    {ω : LRBond → Bool | percolatesFromZero (blockGoodInd L) (blockLinkInd L) ω} ⊆
      {ω : LRBond → Bool | (cluster ω 0).Infinite} := fun ω hω ↦ by
  have h0mem : (0 : ℤ) ∈ blockSites L 0 := mem_blockSites_zero.mpr ⟨le_rfl, by exact_mod_cast hL⟩
  have hinf : ∀ n : ℕ, ∃ z ∈ cluster ω 0, (n : ℤ) ≤ z := fun n ↦ by
    obtain ⟨r, hr⟩ := hω n
    have hreach : ∀ k : ℕ, (hk : k ≤ n) →
        ∀ v ∈ blockSites L (natPathPos r ⟨k, Nat.lt_succ_of_le hk⟩),
          (lrOpenGraph ω).Reachable 0 v := fun k ↦ by
      induction k with
      | zero =>
        exact fun _ _ hv ↦ reachable_within_goodBlock
          ((blockGoodInd_eq_true L 0 ω).mp (by simpa using hr.1 0)) h0mem hv
      | succ k ih =>
        intro hk v hv; let kf : Fin n := ⟨k, hk⟩
        obtain ⟨u, hu⟩ := blockSites_nonempty hL (natPathPos r kf.castSucc)
        obtain ⟨x, hx, y, hy, hxy⟩ := by
          have hlk := (blockLinkInd_eq_true L (natPathBond r kf) ω).mp (hr.2 kf)
          rwa [natPathBond_def] at hlk
        exact ((ih (Nat.le_of_lt hk) u hu).trans
          (reachable_within_goodBlock ((blockGoodInd_eq_true L _ ω).mp (hr.1 kf.castSucc)) hu
            hx)).trans ((SimpleGraph.Adj.reachable hxy).trans
          (reachable_within_goodBlock ((blockGoodInd_eq_true L _ ω).mp (hr.1 kf.succ)) hy hv))
    let z : ℤ := (natPathPos r (Fin.last n) : ℤ) * (L : ℤ)
    refine ⟨z, hreach n le_rfl z ?_, ?_⟩
    · rw [mem_blockSites, add_mul, one_mul]
      exact ⟨le_rfl, lt_add_of_pos_right _ (by exact_mod_cast hL)⟩
    · have hn_le : n ≤ natPathPos r (Fin.last n) := by
        simpa [natPathPos_last] using
          Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ Nat.succ_le_of_lt (r k).pos
      nlinarith [show (1 : ℤ) ≤ L from by exact_mod_cast hL,
        show (n : ℤ) ≤ natPathPos r (Fin.last n) from by exact_mod_cast hn_le]
  exact Set.infinite_of_forall_exists_gt fun N ↦
    let ⟨z, hz, hzN⟩ := hinf (N.toNat + 1); ⟨z, hz, by omega⟩

/-- Coarse-grained block second-moment lower bound on $\theta(C)$ for $L \ge 1$, $\sigma > 0$,
and $0 < C \le 1$. -/
theorem theta_ge_block_second_moment {L : ℕ} (hL : 1 ≤ L) {σ C : ℝ} (hσ : 0 < σ)
    (hC0 : 0 < C) (hC1 : C ≤ 1) {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2))
    (hS_sum : Summable (fun r : ℕ+ ↦ π r ^ 2 * (1 / blockLinkProb σ C L r - 1))) :
    1 - overlapSum π *
        ((1 - goodBlockProb σ C L) + ∑' r : ℕ+, π r ^ 2 * (1 / blockLinkProb σ C L r - 1)) ≤
      theta σ C := by
  have hG_meas : ∀ i : ℕ, Measurable (blockGoodInd L i) := fun i ↦ measurable_to_bool
    (by convert measurableSet_isGoodBlock L (i : ℤ) using 1; ext ω; simp)
  have hL_meas : ∀ e : NatBond, Measurable (blockLinkInd L e) := fun e ↦ measurable_to_bool
    (by convert measurableSet_blocksLinked L e.1.1 e.1.2 using 1; ext ω; simp)
  have hG_prob : ∀ i : ℕ, (lrMeasure σ C).real {ω | blockGoodInd L i ω = true} =
      goodBlockProb σ C L := fun i ↦ by
    convert lrMeasure_isGoodBlock_eq σ C L i using 2; ext ω; simp
  have hL_prob : ∀ e : NatBond, (lrMeasure σ C).real {ω | blockLinkInd L e ω = true} =
      blockLinkProb σ C L (natBondLen e) := fun e ↦ by
    have he_lt : (e.1.1 : ℤ) < (e.1.2 : ℤ) := Int.ofNat_lt.mpr e.2
    rw [show {ω : LRBond → Bool | blockLinkInd L e ω = true} =
        {ω | blocksLinked ω L e.1.1 e.1.2} from by ext ω; simp,
      lrMeasure_blocksLinked_eq hσ.le hC0.le hC1 L he_lt,
      show (⟨((e.1.2 : ℤ) - (e.1.1 : ℤ)).toNat, Int.lt_toNat.mpr (sub_pos.mpr he_lt)⟩ : ℕ+) =
        natBondLen e from PNat.eq (by rw [natBondLen_coe, PNat.mk_coe]; omega)]
  exact (percolatesFromZero_ge_second_moment hG_meas hL_meas
    (iIndepFun_blockGood_blockLink σ C L) (goodBlockProb_pos hσ.le hC0 hC1 hL)
    (goodBlockProb_le_one σ C L) hG_prob (fun r ↦ blockLinkProb_pos hσ hC0 hC1 hL r)
    (fun r ↦ blockLinkProb_le_one hσ.le hC0.le hC1 L r) hL_prob hπ_nn hπ_sum hW_sum hS_sum).trans
    (theta_def σ C ▸ measureReal_mono (percolatesFromZero_block_subset_cluster_infinite hL))

/-- Upper bound $C_c(\sigma) \le C$ from the coarse-grained block second-moment inequality. -/
theorem critC_le_of_block_second_moment {L : ℕ} (hL : 1 ≤ L) {σ C : ℝ} (hσ : 0 < σ)
    (hC0 : 0 < C) (hC1 : C ≤ 1) {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2))
    (hS_sum : Summable (fun r : ℕ+ ↦ π r ^ 2 * (1 / blockLinkProb σ C L r - 1)))
    (hlt : overlapSum π *
        ((1 - goodBlockProb σ C L) + ∑' r : ℕ+, π r ^ 2 * (1 / blockLinkProb σ C L r - 1)) < 1) :
    critC σ ≤ C :=
  critC_def σ ▸ csInf_le ⟨0, fun _ h ↦ h.1.1.le⟩ ⟨⟨hC0, hC1⟩, lt_of_lt_of_le (sub_pos.mpr hlt)
    (theta_ge_block_second_moment hL hσ hC0 hC1 hπ_nn hπ_sum hW_sum hS_sum)⟩

end DisjointBlockIndependenceAndTheorem

end Papers.arxiv_2610_11872
