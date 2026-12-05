module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05366.MainProfile

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Three-Stream Pólya-Urn Recursive Decomposition of Uniform Random Recursive Trees

This module defines the constant-`1` weight sequence `unitWeight` ($f \equiv 1$, governing uniform
random recursive trees) and constructs a three-stream product realization `threeStreamTree` on
`ThreeStreamSample = CanonicalTreeSample × (CanonicalTreeSample × CanonicalTreeSample)` under
standard Lean axioms:

1. Stream 1 (`ω.1`) and Stream 2 (`ω.2.1`) drive two independent canonical uniform recursive tree
   processes `canonicalTree unitWeight`;
2. Stream 3 (`ω.2.2`) drives a classical Pólya$(1, 1)$ urn routing process whose subtree step
   counts $(a_m, b_m)$ satisfy $a_m + b_m = m$, $\mathbb{P}(a_m = k) = 1 / (m + 1)$ for
   $0 \le k \le m$, and $\exists K \ge 2$ with $a_m, b_m \ge \lfloor m / K \rfloor$ infinitely
   often almost surely;
3. Grafting the two subtrees across the root edge `(0, 1)` yields a genuine
   `IsDepthWeightedTreeProcess unitWeight threeStreamMeasure threeStreamTree` satisfying
   $\mathcal{L}_{m+1}(z) = \mathcal{L}^{(1)}_{a_m}(z) + e^z \mathcal{L}^{(2)}_{b_m}(z)$ identically.

## Main declarations

* `Papers.arxiv_2607_05366.unitWeight`: constant weight sequence $f(k) = 1$.
* `Papers.arxiv_2607_05366.unitWeight_satisfies_hypotheses`: joint inhabitation of
  `IsBoundedWeight`, `HasErgodicLogWeight`, and `IsDepthWeightedTreeProcess` for `unitWeight`.
* `Papers.arxiv_2607_05366.threeStreamMeasure`, `Papers.arxiv_2607_05366.threeStreamTree`,
  `Papers.arxiv_2607_05366.threeStreamTree_isDepthWeightedTreeProcess`: three-stream Pólya-urn
  realization of uniform random recursive trees.
* `Papers.arxiv_2607_05366.ae_exists_frequently_threeStream_profileLaplace`: almost-sure balanced
  infinitely-often subtree Laplace decomposition.
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Unit weight sequence $f \equiv 1$ -/

/-- Unit weight sequence $f \equiv 1$ (uniform random recursive trees). -/
def unitWeight : ℕ → ℝ := fun _ ↦ 1

theorem unitWeight_def : unitWeight = fun _ ↦ 1 := by rfl

@[simp]
theorem unitWeight_apply (k : ℕ) : unitWeight k = 1 := by rfl

@[simp]
theorem logWeightSum_unitWeight (n : ℕ) : logWeightSum unitWeight n = 0 := by
  simp [logWeightSum_def]

/-- `unitWeight` satisfies `IsBoundedWeight unitWeight 1`. -/
theorem isBoundedWeight_unitWeight : IsBoundedWeight unitWeight 1 :=
  isBoundedWeight_iff.mpr ⟨zero_lt_one, fun _ ↦ ⟨le_rfl, by norm_num⟩⟩

/-- `unitWeight` satisfies `HasErgodicLogWeight unitWeight 0`. -/
theorem hasErgodicLogWeight_unitWeight : HasErgodicLogWeight unitWeight 0 := by
  rw [hasErgodicLogWeight_iff]; simp

/-- Joint non-vacuity witness for the standing hypotheses of Section 3 on `unitWeight` ($c = 1$). -/
theorem unitWeight_satisfies_hypotheses :
    IsBoundedWeight unitWeight 1 ∧
      HasErgodicLogWeight unitWeight 0 ∧
      IsDepthWeightedTreeProcess unitWeight canonicalTreeMeasure (canonicalTree unitWeight) :=
  ⟨isBoundedWeight_unitWeight, hasErgodicLogWeight_unitWeight,
    canonicalTree_isDepthWeightedTreeProcess isBoundedWeight_unitWeight.pos⟩

/-- Every `RecursiveTree n` has deterministic total weight `n + 1` under `unitWeight`. -/
theorem totalWeight_unitWeight {n : ℕ} (t : RecursiveTree n) :
    t.totalWeight unitWeight = (n : ℝ) + 1 := by
  simp [RecursiveTree.totalWeight_def]

/-! ### Three-stream Pólya-urn recursive grafting construction -/

/-- Three-stream product sample space for two independent subtrees plus a Pólya$(1, 1)$ urn. -/
abbrev ThreeStreamSample : Type :=
  CanonicalTreeSample × (CanonicalTreeSample × CanonicalTreeSample)

/-- Product probability measure $\mathbb{P}^{\otimes 3}$ on `ThreeStreamSample`. -/
noncomputable def threeStreamMeasure : Measure ThreeStreamSample :=
  canonicalTreeMeasure.prod (canonicalTreeMeasure.prod canonicalTreeMeasure)

theorem threeStreamMeasure_def :
    threeStreamMeasure =
      canonicalTreeMeasure.prod (canonicalTreeMeasure.prod canonicalTreeMeasure) := by
  rfl

/-- `threeStreamMeasure` is a probability measure. -/
instance instIsProbabilityMeasureThreeStream :
    IsProbabilityMeasure threeStreamMeasure := by
  rw [threeStreamMeasure_def]
  infer_instance

section UrnGrafting

private inductive UrnHist : ℕ → Type
  | nil : UrnHist 0
  | left {m : ℕ} : UrnHist m → UrnHist (m + 1)
  | right {m : ℕ} : UrnHist m → UrnHist (m + 1)

@[reducible, simp]
private def UrnHist.a : {m : ℕ} → UrnHist m → ℕ
  | _, .nil => 0
  | _, .left h => h.a + 1
  | _, .right h => h.a

@[reducible, simp]
private def UrnHist.b : {m : ℕ} → UrnHist m → ℕ
  | _, .nil => 0
  | _, .left h => h.b
  | _, .right h => h.b + 1

private lemma UrnHist.add_eq : ∀ {m : ℕ} (h : UrnHist m), h.a + h.b = m
  | 0, .nil => rfl
  | _ + 1, .left h => by simp only [UrnHist.a, UrnHist.b]; have := h.add_eq; omega
  | _ + 1, .right h => by simp only [UrnHist.a, UrnHist.b]; have := h.add_eq; omega

private def extendEquivLeft {a b m : ℕ} (e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (m + 2)) :
    Fin (a + 2) ⊕ Fin (b + 1) ≃ Fin (m + 3) where
  toFun
    | .inl u => Fin.lastCases (Fin.last (m + 2)) (fun u' ↦ (e (.inl u')).castSucc) u
    | .inr w => (e (.inr w)).castSucc
  invFun := Fin.lastCases (.inl (Fin.last (a + 1))) fun v ↦
    match e.symm v with
    | .inl u' => .inl u'.castSucc
    | .inr w => .inr w
  left_inv x := by
    rcases x with u | w
    · refine Fin.lastCases (by simp) (fun u' ↦ ?_) u
      simp
    · simp
  right_inv y := by
    refine Fin.lastCases (by simp) (fun v ↦ ?_) y
    simp only [Fin.lastCases_castSucc]
    rcases he : e.symm v with u' | w
    · simp [Fin.lastCases_castSucc, ← he]
    · simp [← he]

private def extendEquivRight {a b m : ℕ} (e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (m + 2)) :
    Fin (a + 1) ⊕ Fin (b + 2) ≃ Fin (m + 3) where
  toFun
    | .inl u => (e (.inl u)).castSucc
    | .inr w => Fin.lastCases (Fin.last (m + 2)) (fun w' ↦ (e (.inr w')).castSucc) w
  invFun := Fin.lastCases (.inr (Fin.last (b + 1))) fun v ↦
    match e.symm v with
    | .inl u => .inl u
    | .inr w' => .inr w'.castSucc
  left_inv x := by
    rcases x with u | w
    · simp
    · refine Fin.lastCases (by simp) (fun w' ↦ ?_) w
      simp
  right_inv y := by
    refine Fin.lastCases (by simp) (fun v ↦ ?_) y
    simp only [Fin.lastCases_castSucc]
    rcases he : e.symm v with u | w'
    · simp [← he]
    · simp [Fin.lastCases_castSucc, ← he]

private def nilEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ Fin.last 1)
  invFun := Fin.lastCases (.inr 0) (fun _ ↦ .inl 0)
  left_inv x := by
    rcases x with u | w
    · fin_cases u; rfl
    · fin_cases w; rfl
  right_inv y := by fin_cases y <;> rfl

@[simp]
private lemma nilEquiv_inl (u : Fin 1) : nilEquiv (.inl u) = 0 := rfl

@[simp]
private lemma nilEquiv_inr (w : Fin 1) : nilEquiv (.inr w) = Fin.last 1 := rfl

@[simp]
private lemma extendEquivLeft_inl_last {a b m : ℕ}
    (e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (m + 2)) :
    extendEquivLeft e (.inl (Fin.last (a + 1))) = Fin.last (m + 2) := by
  simp [extendEquivLeft]

@[simp]
private lemma extendEquivLeft_inl_castSucc {a b m : ℕ}
    (e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (m + 2)) (u' : Fin (a + 1)) :
    extendEquivLeft e (.inl u'.castSucc) = (e (.inl u')).castSucc := by
  simp [extendEquivLeft]

@[simp]
private lemma extendEquivLeft_inr {a b m : ℕ}
    (e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (m + 2)) (w : Fin (b + 1)) :
    extendEquivLeft e (.inr w) = (e (.inr w)).castSucc := rfl

@[simp]
private lemma extendEquivRight_inl {a b m : ℕ}
    (e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (m + 2)) (u : Fin (a + 1)) :
    extendEquivRight e (.inl u) = (e (.inl u)).castSucc := rfl

@[simp]
private lemma extendEquivRight_inr_last {a b m : ℕ}
    (e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (m + 2)) :
    extendEquivRight e (.inr (Fin.last (b + 1))) = Fin.last (m + 2) := by
  simp [extendEquivRight]

@[simp]
private lemma extendEquivRight_inr_castSucc {a b m : ℕ}
    (e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (m + 2)) (w' : Fin (b + 1)) :
    extendEquivRight e (.inr w'.castSucc) = (e (.inr w')).castSucc := by
  simp [extendEquivRight]

private def UrnHist.equiv : {m : ℕ} → (h : UrnHist m) →
    Fin (h.a + 1) ⊕ Fin (h.b + 1) ≃ Fin (m + 2)
  | 0, .nil => nilEquiv
  | _ + 1, .left h => extendEquivLeft h.equiv
  | _ + 1, .right h => extendEquivRight h.equiv

@[simp]
private lemma UrnHist.equiv_nil : (UrnHist.nil).equiv = nilEquiv := rfl

@[simp]
private lemma UrnHist.equiv_left {m : ℕ} (h : UrnHist m) :
    (UrnHist.left h).equiv = extendEquivLeft h.equiv := rfl

@[simp]
private lemma UrnHist.equiv_right {m : ℕ} (h : UrnHist m) :
    (UrnHist.right h).equiv = extendEquivRight h.equiv := rfl

private def urnHistEquivBool : (m : ℕ) → UrnHist m ≃ (Fin m → Bool)
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ .nil
      left_inv := fun h ↦ by cases h; rfl
      right_inv := fun f ↦ funext fun i ↦ Fin.elim0 i }
  | m + 1 =>
    { toFun := fun h ↦ match h with
        | .left h' => Fin.snoc (urnHistEquivBool m h') true
        | .right h' => Fin.snoc (urnHistEquivBool m h') false
      invFun := fun r ↦
        if r (Fin.last m) then .left ((urnHistEquivBool m).symm (Fin.init r))
        else .right ((urnHistEquivBool m).symm (Fin.init r))
      left_inv := fun h ↦ by
        cases h with
        | left h' => simp [Fin.snoc_last, Fin.init_snoc]
        | right h' => simp [Fin.snoc_last, Fin.init_snoc]
      right_inv := fun r ↦ by
        dsimp only
        have hsnoc := Fin.snoc_init_self r
        cases hb : r (Fin.last m) <;> (rw [hb] at hsnoc; simp [hsnoc]) }

private instance instFintypeUrnHist (m : ℕ) : Fintype (UrnHist m) :=
  Fintype.ofEquiv (Fin m → Bool) (urnHistEquivBool m).symm

private instance instMeasurableSpaceUrnHist (m : ℕ) : MeasurableSpace (UrnHist m) := ⊤

private instance instDiscreteMeasurableSpaceUrnHist (m : ℕ) :
    DiscreteMeasurableSpace (UrnHist m) := ⟨fun _ ↦ trivial⟩

private noncomputable def graftTree : {m : ℕ} → (h : UrnHist m) →
    RecursiveTree h.a → RecursiveTree h.b → RecursiveTree (m + 1)
  | 0, .nil, _, _ => RecursiveTree.root.attach 0
  | _ + 1, .left h, t₁, t₂ =>
    (graftTree h t₁.init t₂).attach (h.equiv (.inl t₁.attachedParent))
  | _ + 1, .right h, t₁, t₂ =>
    (graftTree h t₁ t₂.init).attach (h.equiv (.inr t₂.attachedParent))

@[simp]
private lemma graftTree_nil (t₁ t₂ : RecursiveTree 0) :
    graftTree .nil t₁ t₂ = RecursiveTree.root.attach 0 := rfl

@[simp]
private lemma graftTree_left {m : ℕ} (h : UrnHist m) (t₁ : RecursiveTree (h.a + 1))
    (t₂ : RecursiveTree h.b) :
    graftTree (.left h) t₁ t₂ =
      (graftTree h t₁.init t₂).attach (h.equiv (.inl t₁.attachedParent)) := rfl

@[simp]
private lemma graftTree_right {m : ℕ} (h : UrnHist m) (t₁ : RecursiveTree h.a)
    (t₂ : RecursiveTree (h.b + 1)) :
    graftTree (.right h) t₁ t₂ =
      (graftTree h t₁ t₂.init).attach (h.equiv (.inr t₂.attachedParent)) := rfl

private lemma depth_graftTree : ∀ {m : ℕ} (h : UrnHist m) (t₁ : RecursiveTree h.a)
    (t₂ : RecursiveTree h.b),
    (∀ u : Fin (h.a + 1), (graftTree h t₁ t₂).depth (h.equiv (.inl u)) = t₁.depth u) ∧
    (∀ w : Fin (h.b + 1), (graftTree h t₁ t₂).depth (h.equiv (.inr w)) = t₂.depth w + 1)
  | 0, .nil, t₁, t₂ => by
    refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
    · fin_cases u
      simp
    · fin_cases w
      rw [graftTree_nil, UrnHist.equiv_nil, nilEquiv_inr, RecursiveTree.depth_attach_last]
      simp
  | _ + 1, .left h, t₁, t₂ => by
    obtain ⟨ih₁, ih₂⟩ := depth_graftTree h t₁.init t₂
    refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun u' ↦ ?_) u
      · rw [graftTree_left, UrnHist.equiv_left, extendEquivLeft_inl_last,
          RecursiveTree.depth_attach_last, ih₁ t₁.attachedParent]
        conv_rhs => rw [← t₁.attach_init_attachedParent]
        rw [RecursiveTree.depth_attach_last]
      · rw [graftTree_left, UrnHist.equiv_left, extendEquivLeft_inl_castSucc,
          RecursiveTree.depth_attach_castSucc, ih₁ u', RecursiveTree.depth_init]
    · rw [graftTree_left, UrnHist.equiv_left, extendEquivLeft_inr,
        RecursiveTree.depth_attach_castSucc, ih₂ w]
  | _ + 1, .right h, t₁, t₂ => by
    obtain ⟨ih₁, ih₂⟩ := depth_graftTree h t₁ t₂.init
    refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
    · rw [graftTree_right, UrnHist.equiv_right, extendEquivRight_inl,
        RecursiveTree.depth_attach_castSucc, ih₁ u]
    · refine Fin.lastCases ?_ (fun w' ↦ ?_) w
      · rw [graftTree_right, UrnHist.equiv_right, extendEquivRight_inr_last,
          RecursiveTree.depth_attach_last, ih₂ t₂.attachedParent]
        conv_rhs => rw [← t₂.attach_init_attachedParent]
        rw [RecursiveTree.depth_attach_last]
      · rw [graftTree_right, UrnHist.equiv_right, extendEquivRight_inr_castSucc,
          RecursiveTree.depth_attach_castSucc, ih₂ w', RecursiveTree.depth_init]

private lemma profileLaplace_graftTree {m : ℕ} (h : UrnHist m) (t₁ : RecursiveTree h.a)
    (t₂ : RecursiveTree h.b) (z : ℂ) :
    (graftTree h t₁ t₂).profileLaplace unitWeight z =
      t₁.profileLaplace unitWeight z + Complex.exp z * t₂.profileLaplace unitWeight z := by
  obtain ⟨hd₁, hd₂⟩ := depth_graftTree h t₁ t₂
  rw [RecursiveTree.profileLaplace_def, ← h.equiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · rw [RecursiveTree.profileLaplace_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [hd₁ u]
  · rw [RecursiveTree.profileLaplace_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [hd₂ w, logWeightSum_unitWeight, Complex.ofReal_zero, sub_zero, Nat.cast_add,
      Nat.cast_one]
    rw [← Complex.exp_add]
    congr 1; ring

private noncomputable def urnThresh (m a : ℕ) : ℝ :=
  ((a : ℝ) + 1) / ((m : ℝ) + 2)

@[irreducible]
private noncomputable def urnRoute (m a : ℕ) (u : ℝ) : Bool := by
  classical exact decide (u ∈ Set.Ico (0 : ℝ) (urnThresh m a))

@[simp]
private lemma urnRoute_eq_true_iff (m a : ℕ) (u : ℝ) :
    urnRoute m a u = true ↔ u ∈ Set.Ico (0 : ℝ) (urnThresh m a) := by
  unfold urnRoute; classical simp

@[simp]
private lemma urnRoute_eq_false_iff (m a : ℕ) (u : ℝ) :
    urnRoute m a u = false ↔ u ∉ Set.Ico (0 : ℝ) (urnThresh m a) := by
  unfold urnRoute; classical simp

private noncomputable def urnHistOf : (m : ℕ) → CanonicalTreeSample → UrnHist m
  | 0, _ => .nil
  | m + 1, ω₃ =>
    if urnRoute m (urnHistOf m ω₃).a (ω₃ m) then .left (urnHistOf m ω₃)
    else .right (urnHistOf m ω₃)

private lemma urnHistOf_congr : ∀ (m : ℕ) {ω₁ ω₂ : CanonicalTreeSample},
    (∀ k < m, ω₁ k = ω₂ k) → urnHistOf m ω₁ = urnHistOf m ω₂
  | 0, _, _, _ => rfl
  | m + 1, _, _, h => by
    have ih := urnHistOf_congr m fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    simp only [urnHistOf, ih, h m (Nat.lt_succ_self m)]

private lemma urnHistOf_a_le {m : ℕ} (h : UrnHist m) : h.a ≤ m := by
  have := h.add_eq; omega

private lemma urnHistOf_b_le {m : ℕ} (h : UrnHist m) : h.b ≤ m := by
  have := h.add_eq; omega

private lemma measurable_urnHistOf : ∀ m : ℕ, Measurable (urnHistOf m)
  | 0 => measurable_const
  | m + 1 => by
    have ih := measurable_urnHistOf m
    have hset : MeasurableSet {ω : CanonicalTreeSample |
        urnRoute m (urnHistOf m ω).a (ω m) = true} := by
      have hunion : {ω : CanonicalTreeSample | urnRoute m (urnHistOf m ω).a (ω m) = true} =
          ⋃ k ∈ Finset.range (m + 1),
            (urnHistOf m ⁻¹' {h : UrnHist m | h.a = k}) ∩
              ((fun ω : CanonicalTreeSample ↦ ω m) ⁻¹' Set.Ico (0 : ℝ) (urnThresh m k)) := by
        ext ω
        simp only [urnRoute_eq_true_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
          Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun hmem ↦ ⟨(urnHistOf m ω).a, Nat.lt_succ_of_le (urnHistOf_a_le _), rfl, hmem⟩,
          fun ⟨k, _, hk, hmem⟩ ↦ hk ▸ hmem⟩
      rw [hunion]
      exact Finset.measurableSet_biUnion _ fun k _ ↦
        (ih trivial).inter (measurable_pi_apply m measurableSet_Ico)
    have hl : Measurable (fun ω ↦ UrnHist.left (urnHistOf m ω)) :=
      fun s _ ↦ ih (t := UrnHist.left ⁻¹' s) trivial
    have hr : Measurable (fun ω ↦ UrnHist.right (urnHistOf m ω)) :=
      fun s _ ↦ ih (t := UrnHist.right ⁻¹' s) trivial
    change Measurable (fun ω ↦ if urnRoute m (urnHistOf m ω).a (ω m) = true then
      UrnHist.left (urnHistOf m ω) else UrnHist.right (urnHistOf m ω))
    exact Measurable.ite hset hl hr

private lemma indepFun_urnHistOf_coord (m : ℕ) :
    IndepFun (urnHistOf m) (fun ω : CanonicalTreeSample ↦ ω m) canonicalTreeMeasure := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hiid : iIndepFun (fun (k : ℕ) (ω : CanonicalTreeSample) ↦ ω k) canonicalTreeMeasure := by
    rw [canonicalTreeMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hfin := hiid.indepFun_finset (Finset.range m) ({m} : Finset ℕ)
    (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) (fun k ↦ measurable_pi_apply k)
  let extRange : (Finset.range m → ℝ) → CanonicalTreeSample := fun y k ↦
    if hk : k < m then y ⟨k, Finset.mem_range.mpr hk⟩ else 0
  have hext : Measurable extRange := measurable_pi_iff.mpr fun k ↦ by
    by_cases hk : k < m
    · simpa [extRange, hk] using
        measurable_pi_apply (⟨k, Finset.mem_range.mpr hk⟩ : Finset.range m)
    · simp [extRange, hk]
  have hcomp := hfin.comp ((measurable_urnHistOf m).comp hext)
    (measurable_pi_apply (⟨m, Finset.mem_singleton_self m⟩ : ({m} : Finset ℕ)))
  rwa [show ((urnHistOf m ∘ extRange) ∘
    fun (ω : CanonicalTreeSample) (i : Finset.range m) ↦ ω i.1) = urnHistOf m from
    funext fun ω ↦ urnHistOf_congr m fun k hk ↦ by simp [extRange, hk]] at hcomp

private lemma coord_probReal_Ico (m : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    canonicalTreeMeasure.real
      ((fun ω : CanonicalTreeSample ↦ ω m) ⁻¹' Set.Ico (0 : ℝ) p) = p := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have heval : canonicalTreeMeasure ((fun ω : CanonicalTreeSample ↦ ω m) ⁻¹' Set.Ico (0 : ℝ) p) =
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ico (0 : ℝ) p) := by
    rw [← Measure.map_apply (measurable_pi_apply m) measurableSet_Ico, canonicalTreeMeasure_def]
    exact congrArg (fun μ ↦ μ (Set.Ico (0 : ℝ) p))
      (Measure.infinitePi_map_eval (fun _ : ℕ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) m)
  rw [measureReal_def, heval, Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right hp₁)),
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp₀]

private lemma urnThresh_bounds (m : ℕ) (h : UrnHist m) :
    0 ≤ urnThresh m h.a ∧ urnThresh m h.a ≤ 1 := by
  have ha : (h.a : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (urnHistOf_a_le h)
  dsimp only [urnThresh]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

private lemma urnHistOf_a_probReal : ∀ (m k : ℕ),
    canonicalTreeMeasure.real {ω : CanonicalTreeSample | (urnHistOf m ω).a = k} =
      if k ≤ m then 1 / ((m : ℝ) + 1) else 0
  | 0, k => by
    rcases k with _ | k
    · have huniv : {ω : CanonicalTreeSample | (urnHistOf 0 ω).a = 0} = Set.univ := by
        ext ω; simp [urnHistOf]
      simp [huniv]
    · have hem : {ω : CanonicalTreeSample | (urnHistOf 0 ω).a = k + 1} = ∅ := by
        ext ω; simp [urnHistOf]
      simp [hem]
  | m + 1, k => by
    by_cases hk : k ≤ m + 1
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]
      let atomOf : UrnHist m → Set CanonicalTreeSample := fun h ↦
        {ω | urnHistOf m ω = h} ∩ {ω | (urnHistOf (m + 1) ω).a = k}
      have hpart : {ω : CanonicalTreeSample | (urnHistOf (m + 1) ω).a = k} =
          ⋃ h ∈ (Finset.univ : Finset (UrnHist m)), atomOf h := by
        ext ω; simp [atomOf]
      have hdisj : Set.PairwiseDisjoint
          (↑(Finset.univ : Finset (UrnHist m)) : Set (UrnHist m)) atomOf :=
        fun h₁ _ h₂ _ hne ↦ Set.disjoint_left.mpr fun ω ha hb ↦ hne (ha.1.symm.trans hb.1)
      have hm_ev : ∀ h : UrnHist m, MeasurableSet (atomOf h) :=
        fun h ↦ (measurable_urnHistOf m (measurableSet_singleton h)).inter
          (((measurable_of_countable UrnHist.a).comp (measurable_urnHistOf (m + 1)))
            (measurableSet_singleton k))
      rw [hpart, measureReal_biUnion_finset hdisj fun h _ ↦ hm_ev h]
      have hterm : ∀ h : UrnHist m,
          canonicalTreeMeasure.real (atomOf h) =
          canonicalTreeMeasure.real {ω | urnHistOf m ω = h} *
            ((if h.a + 1 = k then urnThresh m h.a else 0) +
              (if h.a = k then 1 - urnThresh m h.a else 0)) := fun h ↦ by
        obtain ⟨ht0, ht1⟩ := urnThresh_bounds m h
        by_cases h1 : h.a + 1 = k
        · have h2 : h.a ≠ k := by omega
          have heq : atomOf h =
              (urnHistOf m ⁻¹' {h}) ∩
                ((fun ω : CanonicalTreeSample ↦ ω m) ⁻¹' Set.Ico (0 : ℝ) (urnThresh m h.a)) := by
            ext ω
            simp only [atomOf, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
              Set.mem_singleton_iff, urnHistOf]
            refine ⟨fun ⟨hh, ha⟩ ↦ ⟨hh, ?_⟩, fun ⟨hh, hu⟩ ↦ ⟨hh, ?_⟩⟩
            · rw [hh] at ha
              cases hb : urnRoute m h.a (ω m)
              · simp [hb, h2] at ha
              · exact urnRoute_eq_true_iff _ _ _ |>.mp hb
            · rw [hh, urnRoute_eq_true_iff _ _ _ |>.mpr hu]
              simp [h1]
          have hind := (indepFun_urnHistOf_coord m).measure_inter_preimage_eq_mul
            (s := {h}) (t := Set.Ico (0 : ℝ) (urnThresh m h.a)) trivial measurableSet_Ico
          rw [heq, measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def,
            ← measureReal_def, coord_probReal_Ico m ht0 ht1]
          change canonicalTreeMeasure.real {ω | urnHistOf m ω = h} * urnThresh m h.a = _
          simp [h1, h2]
        · by_cases h2 : h.a = k
          · have heq : atomOf h =
                (urnHistOf m ⁻¹' {h}) ∩
                  ((fun ω : CanonicalTreeSample ↦ ω m) ⁻¹'
                    (Set.Ico (0 : ℝ) (urnThresh m h.a))ᶜ) := by
              ext ω
              simp only [atomOf, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
                Set.mem_singleton_iff, Set.mem_compl_iff, urnHistOf]
              refine ⟨fun ⟨hh, ha⟩ ↦ ⟨hh, ?_⟩, fun ⟨hh, hu⟩ ↦ ⟨hh, ?_⟩⟩
              · rw [hh] at ha
                cases hb : urnRoute m h.a (ω m)
                · exact (urnRoute_eq_false_iff m h.a (ω m)).mp hb
                · simp [hb, h1] at ha
              · rw [hh, (urnRoute_eq_false_iff m h.a (ω m)).mpr hu]
                simp [h2]
            have hind := (indepFun_urnHistOf_coord m).measure_inter_preimage_eq_mul
              (s := {h}) (t := (Set.Ico (0 : ℝ) (urnThresh m h.a))ᶜ) trivial
              measurableSet_Ico.compl
            have hcompl : canonicalTreeMeasure.real
                ((fun ω : CanonicalTreeSample ↦ ω m) ⁻¹' (Set.Ico (0 : ℝ) (urnThresh m h.a))ᶜ) =
                1 - urnThresh m h.a := by
              have hprob : canonicalTreeMeasure
                  (((fun ω : CanonicalTreeSample ↦ ω m) ⁻¹'
                    Set.Ico (0 : ℝ) (urnThresh m h.a))ᶜ) =
                  1 - canonicalTreeMeasure
                    ((fun ω : CanonicalTreeSample ↦ ω m) ⁻¹'
                      Set.Ico (0 : ℝ) (urnThresh m h.a)) :=
                prob_compl_eq_one_sub (measurable_pi_apply m measurableSet_Ico)
              rw [measureReal_def, Set.preimage_compl, hprob,
                ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
                ← measureReal_def, coord_probReal_Ico m ht0 ht1]
            rw [heq, measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def,
              ← measureReal_def, hcompl]
            change canonicalTreeMeasure.real {ω | urnHistOf m ω = h} * (1 - urnThresh m h.a) = _
            simp [h2]
          · have hem : atomOf h = ∅ := by
              ext ω
              simp only [atomOf, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_and]
              intro hh
              rw [urnHistOf, hh]
              cases urnRoute m h.a (ω m) <;> simp [h1, h2]
            simp [hem, h1, h2]
      simp_rw [hterm, mul_add, Finset.sum_add_distrib]
      have hgroup : ∀ j : ℕ,
          ∑ h ∈ Finset.univ.filter (fun h : UrnHist m ↦ h.a = j),
            canonicalTreeMeasure.real {ω | urnHistOf m ω = h} =
          canonicalTreeMeasure.real {ω | (urnHistOf m ω).a = j} := fun j ↦ by
        let cellOf : UrnHist m → Set CanonicalTreeSample := fun h ↦ {ω | urnHistOf m ω = h}
        have hunion : {ω | (urnHistOf m ω).a = j} =
            ⋃ h ∈ Finset.univ.filter (fun h : UrnHist m ↦ h.a = j), cellOf h := by
          ext ω; simp [cellOf]
        have hdisj_c : Set.PairwiseDisjoint
            (↑(Finset.univ.filter (fun h : UrnHist m ↦ h.a = j)) : Set (UrnHist m)) cellOf :=
          fun h₁ _ h₂ _ hne ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hne (ha.symm.trans hb)
        rw [hunion, measureReal_biUnion_finset hdisj_c
          (fun h _ ↦ measurable_urnHistOf m (measurableSet_singleton h))]
      have hsum1 : ∑ x : UrnHist m,
          canonicalTreeMeasure.real {ω | urnHistOf m ω = x} *
            (if x.a + 1 = k then urnThresh m x.a else 0) =
          if 1 ≤ k then ((k : ℝ) / ((m : ℝ) + 2)) * (1 / ((m : ℝ) + 1)) else 0 := by
        rcases k with _ | k'
        · simp
        · simp only [Nat.le_add_left 1 k', ↓reduceIte, Nat.add_right_cancel_iff]
          have hcongr : ∑ x : UrnHist m,
              canonicalTreeMeasure.real {ω | urnHistOf m ω = x} *
                (if x.a = k' then urnThresh m x.a else 0) =
              ∑ x : UrnHist m,
                canonicalTreeMeasure.real {ω | urnHistOf m ω = x} *
                  (if x.a = k' then urnThresh m k' else 0) :=
            Finset.sum_congr rfl fun x _ ↦ by split_ifs with hx <;> simp [hx]
          rw [hcongr]
          simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul]
          rw [hgroup k', urnHistOf_a_probReal m k',
            ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : k' ≤ m) hnot]
          dsimp only [urnThresh]
          push_cast; ring
      have hsum2 : ∑ x : UrnHist m,
          canonicalTreeMeasure.real {ω | urnHistOf m ω = x} *
            (if x.a = k then 1 - urnThresh m x.a else 0) =
          if k ≤ m then (1 - ((k : ℝ) + 1) / ((m : ℝ) + 2)) * (1 / ((m : ℝ) + 1)) else 0 := by
        have hcongr : ∑ x : UrnHist m,
            canonicalTreeMeasure.real {ω | urnHistOf m ω = x} *
              (if x.a = k then 1 - urnThresh m x.a else 0) =
            ∑ x : UrnHist m,
              canonicalTreeMeasure.real {ω | urnHistOf m ω = x} *
                (if x.a = k then 1 - urnThresh m k else 0) :=
          Finset.sum_congr rfl fun x _ ↦ by split_ifs with hx <;> simp [hx]
        rw [hcongr]
        simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul]
        rw [hgroup k, urnHistOf_a_probReal m k]
        by_cases hkm : k ≤ m
        · simp only [hkm, ↓reduceIte, urnThresh]; ring
        · simp [hkm]
      rw [hsum1, hsum2]
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, Nat.zero_le, zero_add, Nat.cast_zero]
        push_cast; field_simp [hm1_pos.ne', hm2_pos.ne']; ring
      · by_cases hkm : k ≤ m
        · simp only [Nat.succ_le_of_lt hk_pos, hkm, ↓reduceIte]
          push_cast; field_simp [hm1_pos.ne', hm2_pos.ne']; ring
        · have hkeq : k = m + 1 := by omega
          subst hkeq
          simp only [Nat.le_add_left 1 m, show ¬(m + 1 ≤ m) by omega, ↓reduceIte, add_zero]
          push_cast; field_simp [hm1_pos.ne', hm2_pos.ne']; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      have hem : {ω : CanonicalTreeSample | (urnHistOf (m + 1) ω).a = k} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ha
        exact hk (ha ▸ urnHistOf_a_le (urnHistOf (m + 1) ω))
      simp [hem]

private lemma ae_goodUrn :
    ∀ᵐ ω₃ ∂canonicalTreeMeasure, ∃ K : ℕ, 2 ≤ K ∧
      ∃ᶠ m in atTop, m / K ≤ (urnHistOf m ω₃).a ∧ m / K ≤ (urnHistOf m ω₃).b := by
  let E_bad : ℕ → ℕ → Set CanonicalTreeSample := fun K m ↦
    {ω₃ | (urnHistOf m ω₃).a < m / K} ∪ {ω₃ | (urnHistOf m ω₃).b < m / K}
  have hP_bad : ∀ {K : ℕ}, 2 ≤ K → ∀ m : ℕ,
      canonicalTreeMeasure (E_bad K m) ≤ ENNReal.ofReal (2 / (K : ℝ)) := by
    intro K hK2 m
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_le_m : m / K ≤ m := Nat.div_le_self m K
    have hdiv_real : ((m / K : ℕ) : ℝ) / ((m : ℝ) + 1) ≤ 1 / (K : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hK_pos]
      have hmul : (m / K) * K ≤ m := Nat.div_mul_le_self m K
      have hm_r : ((m / K : ℕ) : ℝ) * (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmul
      linarith
    let sliceOf : ℕ → Set CanonicalTreeSample := fun j ↦ {ω₃ | (urnHistOf m ω₃).a = j}
    have hdisj_all : ∀ s : Finset ℕ, Set.PairwiseDisjoint (s : Set ℕ) sliceOf :=
      fun _ j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hm_slice : ∀ j : ℕ, MeasurableSet (sliceOf j) := fun j ↦
      ((measurable_of_countable UrnHist.a).comp (measurable_urnHistOf m))
        (measurableSet_singleton j)
    have ha_prob : canonicalTreeMeasure.real {ω₃ | (urnHistOf m ω₃).a < m / K} ≤ 1 / (K : ℝ) := by
      have hunion : {ω₃ : CanonicalTreeSample | (urnHistOf m ω₃).a < m / K} =
          ⋃ j ∈ Finset.range (m / K), sliceOf j := by
        ext ω₃; simp [sliceOf]
      rw [hunion, measureReal_biUnion_finset (hdisj_all _) (fun j _ ↦ hm_slice j)]
      have hterm : ∀ j ∈ Finset.range (m / K),
          canonicalTreeMeasure.real (sliceOf j) = 1 / ((m : ℝ) + 1) :=
        fun j hj ↦ by
          dsimp only [sliceOf]
          rw [urnHistOf_a_probReal m j, ite_eq_left_iff.mpr fun hnot ↦
            absurd ((Finset.mem_range.mp hj).le.trans hdiv_le_m) hnot]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one_div]
      exact hdiv_real
    have hb_prob : canonicalTreeMeasure.real {ω₃ | (urnHistOf m ω₃).b < m / K} ≤ 1 / (K : ℝ) := by
      have hunion : {ω₃ : CanonicalTreeSample | (urnHistOf m ω₃).b < m / K} =
          ⋃ j ∈ Finset.Ico (m - m / K + 1) (m + 1), sliceOf j := by
        ext ω₃
        simp only [sliceOf, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico, exists_prop]
        have hsum := (urnHistOf m ω₃).add_eq
        exact ⟨fun hlt ↦ ⟨(urnHistOf m ω₃).a, ⟨by omega, by omega⟩, rfl⟩,
          fun ⟨j, ⟨hj1, hj2⟩, hjeq⟩ ↦ by omega⟩
      rw [hunion, measureReal_biUnion_finset (hdisj_all _) (fun j _ ↦ hm_slice j)]
      have hterm : ∀ j ∈ Finset.Ico (m - m / K + 1) (m + 1),
          canonicalTreeMeasure.real (sliceOf j) = 1 / ((m : ℝ) + 1) :=
        fun j hj ↦ by
          dsimp only [sliceOf]
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
          rw [urnHistOf_a_probReal m j, ite_eq_left_iff.mpr fun hnot ↦ absurd hjm hnot]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
        (fun (a b : ℕ) (h : b ≤ a) ↦ show (a + 1) - (a - b + 1) = b by omega) m (m / K) hdiv_le_m,
        nsmul_eq_mul, mul_one_div]
      exact hdiv_real
    have hunion_le : canonicalTreeMeasure (E_bad K m) ≤
        canonicalTreeMeasure {ω₃ | (urnHistOf m ω₃).a < m / K} +
          canonicalTreeMeasure {ω₃ | (urnHistOf m ω₃).b < m / K} :=
      measure_union_le _ _
    rw [← ofReal_measureReal (measure_ne_top _ {ω₃ | (urnHistOf m ω₃).a < m / K}),
      ← ofReal_measureReal (measure_ne_top _ {ω₃ | (urnHistOf m ω₃).b < m / K}),
      ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg] at hunion_le
    exact hunion_le.trans
      (ENNReal.ofReal_le_ofReal ((add_le_add ha_prob hb_prob).trans_eq (by ring)))
  let S_bad : Set CanonicalTreeSample :=
    {ω₃ | ¬ ∃ K : ℕ, 2 ≤ K ∧
      ∃ᶠ m in atTop, m / K ≤ (urnHistOf m ω₃).a ∧ m / K ≤ (urnHistOf m ω₃).b}
  rw [ae_iff]
  change canonicalTreeMeasure S_bad = 0
  have hle_all : ∀ k : ℕ,
      canonicalTreeMeasure S_bad ≤ ENNReal.ofReal (2 / ((k : ℝ) + 2)) := fun k ↦ by
    let K : ℕ := k + 2
    have hK2 : 2 ≤ K := Nat.le_add_left 2 k
    let F : ℕ → Set CanonicalTreeSample := fun N ↦ ⋂ m ≥ N, E_bad K m
    have hmono : Monotone F := fun N₁ N₂ hN ω hω ↦ by
      simp only [F, Set.mem_iInter] at hω ⊢
      exact fun m hm ↦ hω m (hN.trans hm)
    have hsub_S : S_bad ⊆ ⋃ N : ℕ, F N := fun ω₃ hnot ↦ by
      have hnotK : ¬ ∃ᶠ m in atTop, m / K ≤ (urnHistOf m ω₃).a ∧ m / K ≤ (urnHistOf m ω₃).b :=
        fun hfreq ↦ hnot ⟨K, hK2, hfreq⟩
      rw [Filter.not_frequently, Filter.eventually_atTop] at hnotK
      obtain ⟨N, hN⟩ := hnotK
      refine Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun m hm ↦ ?_⟩
      have hnm := hN m hm
      rw [not_and_or, not_le, not_le] at hnm
      exact hnm
    have hF_le : ∀ N : ℕ, canonicalTreeMeasure (F N) ≤ ENNReal.ofReal (2 / (K : ℝ)) := fun N ↦
      (measure_mono (fun ω hω ↦ (Set.mem_iInter₂.mp hω) N le_rfl)).trans (hP_bad hK2 N)
    have htend := tendsto_measure_iUnion_atTop (μ := canonicalTreeMeasure) hmono
    have hiU_le : canonicalTreeMeasure (⋃ N : ℕ, F N) ≤ ENNReal.ofReal (2 / (K : ℝ)) :=
      le_of_tendsto htend (Eventually.of_forall hF_le)
    refine (measure_mono hsub_S).trans (hiU_le.trans_eq ?_)
    dsimp only [K]; push_cast; rfl
  have ht0_real : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht0_enn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) / ((k : ℝ) + 2)))
      atTop (nhds 0) := by
    have hc := (ENNReal.continuous_ofReal.tendsto 0).comp ht0_real
    rwa [ENNReal.ofReal_zero] at hc
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht0_enn
    (Eventually.of_forall hle_all)) bot_le

/-- Three-stream Pólya-urn recursive tree sequence realizing `unitWeight` on `ThreeStreamSample`. -/
noncomputable def threeStreamTree : (n : ℕ) → ThreeStreamSample → RecursiveTree n
  | 0, _ => RecursiveTree.root
  | m + 1, ω =>
    graftTree (urnHistOf m ω.2.2)
      (canonicalTree unitWeight (urnHistOf m ω.2.2).a ω.1)
      (canonicalTree unitWeight (urnHistOf m ω.2.2).b ω.2.1)

private lemma threeStreamTree_init_succ (n : ℕ) (ω : ThreeStreamSample) :
    (threeStreamTree (n + 1) ω).init = threeStreamTree n ω := by
  rcases n with _ | m
  · simp [threeStreamTree, urnHistOf]
  · dsimp only [threeStreamTree, urnHistOf]
    cases urnRoute m (urnHistOf m ω.2.2).a (ω.2.2 m) <;> simp

private lemma threeStreamTree_attach_succ (m : ℕ) (ω : ThreeStreamSample) :
    threeStreamTree (m + 2) ω =
      (threeStreamTree (m + 1) ω).attach
        (let h := urnHistOf m ω.2.2
          if urnRoute m h.a (ω.2.2 m) then
            h.equiv (.inl (canonicalTree unitWeight (h.a + 1) ω.1).attachedParent)
          else
            h.equiv (.inr (canonicalTree unitWeight (h.b + 1) ω.2.1).attachedParent)) := by
  dsimp only [threeStreamTree, urnHistOf]
  cases urnRoute m (urnHistOf m ω.2.2).a (ω.2.2 m) <;> simp

private lemma measurable_threeStreamTree : ∀ n : ℕ, Measurable (threeStreamTree n)
  | 0 => measurable_const
  | m + 1 => by
    classical
    have hT₁ := canonicalTree_isDepthWeightedTreeProcess isBoundedWeight_unitWeight.pos
    intro s _
    have hpre : threeStreamTree (m + 1) ⁻¹' s =
        ⋃ h : UrnHist m, ⋃ t₁ : RecursiveTree h.a, ⋃ t₂ : RecursiveTree h.b,
          if graftTree h t₁ t₂ ∈ s then
            (canonicalTree unitWeight h.a ⁻¹' {t₁}) ×ˢ
              ((canonicalTree unitWeight h.b ⁻¹' {t₂}) ×ˢ (urnHistOf m ⁻¹' {h}))
          else ∅ := by
      ext ⟨ω₁, ω₂, ω₃⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, threeStreamTree]
      refine ⟨fun hs ↦ ⟨urnHistOf m ω₃, canonicalTree unitWeight _ ω₁,
        canonicalTree unitWeight _ ω₂, ?_⟩, ?_⟩
      · simp only [hs, ↓reduceIte, Set.mem_prod, Set.mem_preimage]
        exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨h, t₁, t₂, hmem⟩
        by_cases hg : graftTree h t₁ t₂ ∈ s
        · simp only [hg, ↓reduceIte, Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff] at hmem
          obtain ⟨ht₁, ht₂, hh⟩ := hmem
          subst hh; subst ht₁; subst ht₂; exact hg
        · simp only [hg, ↓reduceIte, Set.mem_empty_iff_false] at hmem
    rw [hpre]
    refine MeasurableSet.iUnion fun h ↦ MeasurableSet.iUnion fun t₁ ↦
      MeasurableSet.iUnion fun t₂ ↦ ?_
    split_ifs
    · exact (hT₁.measurable_tree h.a (measurableSet_singleton t₁)).prod
        ((hT₁.measurable_tree h.b (measurableSet_singleton t₂)).prod
          (measurable_urnHistOf m (measurableSet_singleton h)))
    · exact MeasurableSet.empty

/-- `threeStreamTree` under `threeStreamMeasure` is a genuine `IsDepthWeightedTreeProcess` for
`unitWeight`. -/
theorem threeStreamTree_isDepthWeightedTreeProcess :
    IsDepthWeightedTreeProcess unitWeight threeStreamMeasure threeStreamTree where
  measurable_tree := measurable_threeStreamTree
  init_succ := threeStreamTree_init_succ
  measure_attach n A hA v := by
    classical
    have hT₁ := canonicalTree_isDepthWeightedTreeProcess isBoundedWeight_unitWeight.pos
    rw [treeFiltration_eq_comap_of_init measurable_threeStreamTree threeStreamTree_init_succ n]
      at hA
    obtain ⟨S, _, rfl⟩ := hA
    rcases n with _ | m
    · rw [Fin.eq_zero v]
      have hatt :
          {ω : ThreeStreamSample |
            (threeStreamTree (0 + 1) ω).attachedParent = (0 : Fin 1)} = Set.univ := by
        ext ω; simp [threeStreamTree, urnHistOf]
      rw [hatt, Set.inter_univ, setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ))
          ((measurable_threeStreamTree 0) trivial) (fun ω _ ↦ by
            simp [RecursiveTree.eq_root (threeStreamTree 0 ω)]),
        setIntegral_const, smul_eq_mul, mul_one]
    · let idxType := Σ h : UrnHist m, RecursiveTree h.a × RecursiveTree h.b
      let rectOf : idxType → Set ThreeStreamSample := fun ⟨h, t₁, t₂⟩ ↦
        (canonicalTree unitWeight h.a ⁻¹' {t₁}) ×ˢ
          ((canonicalTree unitWeight h.b ⁻¹' {t₂}) ×ˢ (urnHistOf m ⁻¹' {h}))
      have hm_rect : ∀ p : idxType, MeasurableSet (rectOf p) := fun ⟨h, t₁, t₂⟩ ↦
        (hT₁.measurable_tree h.a (measurableSet_singleton t₁)).prod
          ((hT₁.measurable_tree h.b (measurableSet_singleton t₂)).prod
            (measurable_urnHistOf m (measurableSet_singleton h)))
      have hdisj_rect : ∀ p₁ p₂ : idxType, p₁ ≠ p₂ → Disjoint (rectOf p₁) (rectOf p₂) := by
        rintro ⟨h₁, t₁, t₂⟩ ⟨h₂, s₁, s₂⟩ hne
        rw [Set.disjoint_left]
        rintro ⟨ω₁, ω₂, ω₃⟩ ⟨ha₁, hb₁, hh₁⟩ ⟨ha₂, hb₂, hh₂⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha₁ hb₁ hh₁ ha₂ hb₂ hh₂
        have heqh : h₁ = h₂ := hh₁.symm.trans hh₂
        subst heqh
        exact hne (Sigma.ext rfl (heq_of_eq (Prod.ext (ha₁.symm.trans ha₂) (hb₁.symm.trans hb₂))))
      let F_idx : Finset idxType :=
        Finset.univ.filter fun p ↦ graftTree p.1 p.2.1 p.2.2 ∈ S
      have hA_eq : threeStreamTree (m + 1) ⁻¹' S = ⋃ p ∈ F_idx, rectOf p := by
        ext ⟨ω₁, ω₂, ω₃⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, F_idx, Finset.mem_filter, Finset.mem_univ,
          true_and, rectOf, exists_prop, threeStreamTree]
        refine ⟨fun hs ↦ ⟨⟨urnHistOf m ω₃, canonicalTree unitWeight _ ω₁,
          canonicalTree unitWeight _ ω₂⟩, hs, rfl, rfl, rfl⟩, ?_⟩
        rintro ⟨⟨h, t₁, t₂⟩, hs, rfl, rfl, rfl⟩
        exact hs
      have hm_att : MeasurableSet
          {ω : ThreeStreamSample | (threeStreamTree (m + 2) ω).attachedParent = v} :=
        ((measurable_of_countable RecursiveTree.attachedParent).comp
          (measurable_threeStreamTree (m + 2))) (measurableSet_singleton v)
      have hrect_step : ∀ p : idxType,
          threeStreamMeasure.real
            (rectOf p ∩ {ω | (threeStreamTree (m + 2) ω).attachedParent = v}) =
          threeStreamMeasure.real (rectOf p) * (1 / ((m : ℝ) + 2)) := by
        rintro ⟨h, t₁, t₂⟩
        have hrect_prob : threeStreamMeasure.real (rectOf ⟨h, t₁, t₂⟩) =
            canonicalTreeMeasure.real (canonicalTree unitWeight h.a ⁻¹' {t₁}) *
              (canonicalTreeMeasure.real (canonicalTree unitWeight h.b ⁻¹' {t₂}) *
                canonicalTreeMeasure.real (urnHistOf m ⁻¹' {h})) := by
          rw [threeStreamMeasure_def]
          dsimp only [rectOf]
          rw [measureReal_prod_prod, measureReal_prod_prod]
        obtain ⟨ht0, ht1⟩ := urnThresh_bounds m h
        have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        rcases hsymm : h.equiv.symm v with u₀ | w₀
        · have hv_eq : v = h.equiv (.inl u₀) := by rw [← hsymm, Equiv.apply_symm_apply]
          have hinter_eq : rectOf ⟨h, t₁, t₂⟩ ∩
              {ω | (threeStreamTree (m + 2) ω).attachedParent = v} =
              (canonicalTree unitWeight (h.a + 1) ⁻¹' {t₁.attach u₀}) ×ˢ
                ((canonicalTree unitWeight h.b ⁻¹' {t₂}) ×ˢ
                  ((urnHistOf m ⁻¹' {h}) ∩
                    ((fun ω₃ : CanonicalTreeSample ↦ ω₃ m) ⁻¹'
                      Set.Ico (0 : ℝ) (urnThresh m h.a)))) := by
            ext ⟨ω₁, ω₂, ω₃⟩
            simp only [rectOf, Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage,
              Set.mem_singleton_iff, Set.mem_ofPred_eq, hv_eq]
            rw [threeStreamTree_attach_succ m (ω₁, ω₂, ω₃), RecursiveTree.attachedParent_attach]
            dsimp only
            refine ⟨fun ⟨⟨ht₁, ht₂, hh⟩, hatt⟩ ↦ ?_, fun ⟨hatt₁, ht₂, hh, hu⟩ ↦ ?_⟩
            · subst hh
              cases hb : urnRoute m (urnHistOf m ω₃).a (ω₃ m)
              · simp [hb] at hatt
              · simp only [hb, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at hatt
                refine ⟨?_, ht₂, rfl, (urnRoute_eq_true_iff _ _ _).mp hb⟩
                conv_lhs =>
                  rw [← (canonicalTree unitWeight ((urnHistOf m ω₃).a + 1)
                    ω₁).attach_init_attachedParent, canonicalTree_init_succ, ht₁, hatt]
            · have ht₁ : canonicalTree unitWeight h.a ω₁ = t₁ := by
                rw [← canonicalTree_init_succ unitWeight h.a ω₁, hatt₁, RecursiveTree.init_attach]
              have hu₀ : (canonicalTree unitWeight (h.a + 1) ω₁).attachedParent = u₀ := by
                rw [hatt₁, RecursiveTree.attachedParent_attach]
              refine ⟨⟨ht₁, ht₂, hh⟩, ?_⟩
              subst hh
              rw [(urnRoute_eq_true_iff _ _ _).mpr hu, hu₀]
              simp
          have hind_urn := (indepFun_urnHistOf_coord m).measure_inter_preimage_eq_mul
            (s := {h}) (t := Set.Ico (0 : ℝ) (urnThresh m h.a)) trivial measurableSet_Ico
          have hurn_prob : canonicalTreeMeasure.real
              ((urnHistOf m ⁻¹' {h}) ∩
                ((fun ω₃ : CanonicalTreeSample ↦ ω₃ m) ⁻¹' Set.Ico (0 : ℝ) (urnThresh m h.a))) =
              canonicalTreeMeasure.real (urnHistOf m ⁻¹' {h}) * urnThresh m h.a := by
            rw [measureReal_def, hind_urn, ENNReal.toReal_mul, ← measureReal_def,
              ← measureReal_def, coord_probReal_Ico m ht0 ht1]
          conv_lhs =>
            rw [hinter_eq, threeStreamMeasure_def, measureReal_prod_prod, measureReal_prod_prod,
              hurn_prob, hT₁.measureReal_preimage_attach t₁ u₀, totalWeight_unitWeight t₁,
              unitWeight_apply]
          rw [hrect_prob]
          dsimp only [urnThresh]
          have ha1_pos : (0 : ℝ) < (h.a : ℝ) + 1 := by positivity
          field_simp [ha1_pos.ne', hm2_pos.ne']
        · have hv_eq : v = h.equiv (.inr w₀) := by rw [← hsymm, Equiv.apply_symm_apply]
          have hinter_eq : rectOf ⟨h, t₁, t₂⟩ ∩
              {ω | (threeStreamTree (m + 2) ω).attachedParent = v} =
              (canonicalTree unitWeight h.a ⁻¹' {t₁}) ×ˢ
                ((canonicalTree unitWeight (h.b + 1) ⁻¹' {t₂.attach w₀}) ×ˢ
                  ((urnHistOf m ⁻¹' {h}) ∩
                    ((fun ω₃ : CanonicalTreeSample ↦ ω₃ m) ⁻¹'
                      (Set.Ico (0 : ℝ) (urnThresh m h.a))ᶜ))) := by
            ext ⟨ω₁, ω₂, ω₃⟩
            simp only [rectOf, Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage,
              Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, hv_eq]
            rw [threeStreamTree_attach_succ m (ω₁, ω₂, ω₃), RecursiveTree.attachedParent_attach]
            dsimp only
            refine ⟨fun ⟨⟨ht₁, ht₂, hh⟩, hatt⟩ ↦ ?_, fun ⟨ht₁, hatt₂, hh, hu⟩ ↦ ?_⟩
            · subst hh
              cases hb : urnRoute m (urnHistOf m ω₃).a (ω₃ m)
              · simp only [hb, Bool.false_eq_true, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq,
                  Sum.inr.injEq] at hatt
                refine ⟨ht₁, ?_, rfl, (urnRoute_eq_false_iff _ _ _).mp hb⟩
                conv_lhs =>
                  rw [← (canonicalTree unitWeight ((urnHistOf m ω₃).b + 1)
                    ω₂).attach_init_attachedParent, canonicalTree_init_succ, ht₂, hatt]
              · simp [hb] at hatt
            · have ht₂ : canonicalTree unitWeight h.b ω₂ = t₂ := by
                rw [← canonicalTree_init_succ unitWeight h.b ω₂, hatt₂, RecursiveTree.init_attach]
              have hw₀ : (canonicalTree unitWeight (h.b + 1) ω₂).attachedParent = w₀ := by
                rw [hatt₂, RecursiveTree.attachedParent_attach]
              refine ⟨⟨ht₁, ht₂, hh⟩, ?_⟩
              subst hh
              rw [(urnRoute_eq_false_iff _ _ _).mpr hu, hw₀]
              simp
          have hind_urn := (indepFun_urnHistOf_coord m).measure_inter_preimage_eq_mul
            (s := {h}) (t := (Set.Ico (0 : ℝ) (urnThresh m h.a))ᶜ) trivial measurableSet_Ico.compl
          have hcompl : canonicalTreeMeasure.real
              ((fun ω₃ : CanonicalTreeSample ↦ ω₃ m) ⁻¹' (Set.Ico (0 : ℝ) (urnThresh m h.a))ᶜ) =
              ((h.b : ℝ) + 1) / ((m : ℝ) + 2) := by
            have hprob : canonicalTreeMeasure
                (((fun ω₃ : CanonicalTreeSample ↦ ω₃ m) ⁻¹'
                  Set.Ico (0 : ℝ) (urnThresh m h.a))ᶜ) =
                1 - canonicalTreeMeasure
                  ((fun ω₃ : CanonicalTreeSample ↦ ω₃ m) ⁻¹'
                    Set.Ico (0 : ℝ) (urnThresh m h.a)) :=
              prob_compl_eq_one_sub (measurable_pi_apply m measurableSet_Ico)
            rw [measureReal_def, Set.preimage_compl, hprob,
              ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
              ← measureReal_def, coord_probReal_Ico m ht0 ht1]
            dsimp only [urnThresh]
            have hsum_ab : (h.a : ℝ) + (h.b : ℝ) = (m : ℝ) := by exact_mod_cast h.add_eq
            field_simp [hm2_pos.ne']
            linarith
          have hurn_prob : canonicalTreeMeasure.real
              ((urnHistOf m ⁻¹' {h}) ∩
                ((fun ω₃ : CanonicalTreeSample ↦ ω₃ m) ⁻¹'
                  (Set.Ico (0 : ℝ) (urnThresh m h.a))ᶜ)) =
              canonicalTreeMeasure.real (urnHistOf m ⁻¹' {h}) *
                (((h.b : ℝ) + 1) / ((m : ℝ) + 2)) := by
            rw [measureReal_def, hind_urn, ENNReal.toReal_mul, ← measureReal_def,
              ← measureReal_def, hcompl]
          conv_lhs =>
            rw [hinter_eq, threeStreamMeasure_def, measureReal_prod_prod, measureReal_prod_prod,
              hurn_prob, hT₁.measureReal_preimage_attach t₂ w₀, totalWeight_unitWeight t₂,
              unitWeight_apply]
          rw [hrect_prob]
          have hb1_pos : (0 : ℝ) < (h.b : ℝ) + 1 := by positivity
          field_simp [hb1_pos.ne', hm2_pos.ne']
      have hdisj_F : Set.PairwiseDisjoint (F_idx : Set idxType) rectOf :=
        fun p₁ _ p₂ _ hne ↦ hdisj_rect p₁ p₂ hne
      have hdisj_inter : Set.PairwiseDisjoint (F_idx : Set idxType)
          (fun p ↦ rectOf p ∩ {ω | (threeStreamTree (m + 2) ω).attachedParent = v}) :=
        fun p₁ _ p₂ _ hne ↦ (hdisj_rect p₁ p₂ hne).mono Set.inter_subset_left Set.inter_subset_left
      rw [hA_eq, Set.iUnion₂_inter,
        measureReal_biUnion_finset hdisj_inter (fun p _ ↦ (hm_rect p).inter hm_att),
        Finset.sum_congr rfl fun p _ ↦ hrect_step p, ← Finset.sum_mul,
        ← measureReal_biUnion_finset hdisj_F (fun p _ ↦ hm_rect p), ← hA_eq,
        setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ) / ((m : ℝ) + 2))
          ((measurable_threeStreamTree (m + 1)) trivial)
          (fun ω _ ↦ by
            dsimp only
            rw [unitWeight_apply, totalWeight_unitWeight (threeStreamTree (m + 1) ω)]
            push_cast; ring),
        setIntegral_const, smul_eq_mul]

/-- Almost surely under `threeStreamMeasure`, there exists an integer $K \ge 2$ such that
infinitely often `threeStreamTree (m + 1)` splits into subtrees of sizes $a_m, b_m \in
[\lfloor m / K \rfloor, m]$ satisfying
$\mathcal{L}_{m+1}(z) = \mathcal{L}^{(1)}_{a_m}(z) + e^z \mathcal{L}^{(2)}_{b_m}(z)$ for all
$z \in \mathbb{C}$. -/
theorem ae_exists_frequently_threeStream_profileLaplace :
    ∀ᵐ ω ∂threeStreamMeasure, ∃ K : ℕ, 2 ≤ K ∧
      ∃ᶠ m in Filter.atTop, ∃ a b : ℕ, m / K ≤ a ∧ a ≤ m ∧ m / K ≤ b ∧ b ≤ m ∧
        ∀ z : ℂ, (threeStreamTree (m + 1) ω).profileLaplace unitWeight z =
          (canonicalTree unitWeight a ω.1).profileLaplace unitWeight z +
            Complex.exp z * (canonicalTree unitWeight b ω.2.1).profileLaplace unitWeight z := by
  have hae_urn : ∀ᵐ ω ∂threeStreamMeasure, ∃ K : ℕ, 2 ≤ K ∧
      ∃ᶠ m in atTop, m / K ≤ (urnHistOf m ω.2.2).a ∧ m / K ≤ (urnHistOf m ω.2.2).b := by
    rw [threeStreamMeasure_def, ae_iff]
    have h0 := ae_iff.mp ae_goodUrn
    have heq : {ω : ThreeStreamSample | ¬ ∃ K : ℕ, 2 ≤ K ∧
        ∃ᶠ m in atTop, m / K ≤ (urnHistOf m ω.2.2).a ∧ m / K ≤ (urnHistOf m ω.2.2).b} =
        Set.univ ×ˢ (Set.univ ×ˢ {ω₃ | ¬ ∃ K : ℕ, 2 ≤ K ∧
          ∃ᶠ m in atTop, m / K ≤ (urnHistOf m ω₃).a ∧ m / K ≤ (urnHistOf m ω₃).b}) := by
      ext ⟨_, _, _⟩; simp
    rw [heq, Measure.prod_prod, Measure.prod_prod, h0, mul_zero, mul_zero]
  filter_upwards [hae_urn] with ω ⟨K, hK2, hfreq⟩
  refine ⟨K, hK2, hfreq.mono fun m ⟨ha_ge, hb_ge⟩ ↦ ?_⟩
  let h := urnHistOf m ω.2.2
  exact ⟨h.a, h.b, ha_ge, urnHistOf_a_le h, hb_ge, urnHistOf_b_le h,
    fun z ↦ profileLaplace_graftTree h _ _ z⟩

end UrnGrafting

end Papers.arxiv_2607_05366
