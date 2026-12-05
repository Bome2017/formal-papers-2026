module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Harding and Ilya Shapirovsky, "On Modal Logics of Connectedness in Metric Spaces",
arXiv:2606.31880, https://arxiv.org/abs/2606.31880, EPTCS 447 (2026), pp. 484-499,
doi:10.4204/EPTCS.447.27. Original paper copyright (c) 2026 John Harding and Ilya Shapirovsky,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Basic.Finite.Sum

/-!
# Quasiparks, Transitive Quasitrees, and Shehtman's Preimage Theorem

Formalization of the order-theoretic foundations for completeness with respect to connected metric
spaces from John Harding and Ilya Shapirovsky, *On Modal Logics of Connectedness in Metric Spaces*
(`arXiv:2606.31880`, `sections/4-5-MetrComp.tex`), together with the
quasipark p-morphic preimage theorem of Shehtman (1999).

## Main declarations

- **Preorders, clusters, trees, and quasitrees**:
  `MetricModalLogic.upset`, `MetricModalLogic.downset`, `MetricModalLogic.cluster`,
  `MetricModalLogic.IsTransTree`, `MetricModalLogic.IsQuasitree`,
  `MetricModalLogic.isQuasitree_iff_of_finite`.
- **Non-trivial loops and quasiparks**:
  `MetricModalLogic.covAdj`, `MetricModalLogic.HasNontrivialLoop`,
  `MetricModalLogic.IsQuasipark`, `MetricModalLogic.not_hasNontrivialLoop_iff_isAcyclic`.
- **Properties of frames for `S4UC_{<1}`**:
  `MetricModalLogic.le_imp_rel_of_s4uc1`, `MetricModalLogic.upset_isClique_of_s4uc1`,
  `MetricModalLogic.rel_mono_of_s4uc1`.
- **Hasse-forest path uniqueness and quasipark structure**:
  `MetricModalLogic.exists_covBy_walk_of_le`,
  `MetricModalLogic.hasse_path_eq_of_not_hasNontrivialLoop`,
  `MetricModalLogic.IsQuasipark.isQuasitree_ici`,
  `MetricModalLogic.IsQuasipark.exists_least_inter_ici`,
  `MetricModalLogic.IsQuasipark.isQuasitree_inter_ici`.
- **Shehtman's quasipark preimage theorem and decomposition**:
  `MetricModalLogic.exists_quasipark_pMorphism`,
  `MetricModalLogic.IsQuasipark.decomposition`.

## Source correspondence

Source file: `sections/4-5-MetrComp.tex`:

- `\label{sub:quasi}` (preliminary definitions): `MetricModalLogic.upset`,
  `MetricModalLogic.downset`, `MetricModalLogic.cluster`, `MetricModalLogic.IsTransTree`,
  `MetricModalLogic.IsQuasitree`, `MetricModalLogic.isQuasitree_iff_of_finite`,
  `MetricModalLogic.covAdj`, `MetricModalLogic.HasNontrivialLoop`,
  `MetricModalLogic.IsQuasipark`.
- `\label{prop:prop-of-suit}`: `MetricModalLogic.le_imp_rel_of_s4uc1`,
  `MetricModalLogic.upset_isClique_of_s4uc1`, `MetricModalLogic.rel_mono_of_s4uc1`.
- `\label{prop:quasipark-basic}`: `MetricModalLogic.IsQuasipark.isQuasitree_ici`,
  `MetricModalLogic.IsQuasipark.exists_least_inter_ici`,
  `MetricModalLogic.IsQuasipark.isQuasitree_inter_ici`.
- Shehtman (1999) Lemma 13 (used in `\label{cor:suitable}`):
  `MetricModalLogic.exists_quasipark_pMorphism`.
- `\label{sub:spaceX}` (quasipark decomposition): `MetricModalLogic.IsQuasipark.decomposition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MetricModalLogic

private lemma finite_antisymmetrization {W : Type*} [Preorder W] [Finite W] :
    Finite (Antisymmetrization W (· ≤ ·)) :=
  Quotient.finite _

/-! ### Preorders, upsets, downsets, clusters, trees, and quasitrees -/

section PreorderBasics

variable {W : Type*} [Preorder W]

/-- The upward closure (upset) of a set `U` in a preorder `W`. -/
def upset (U : Set W) : Set W := ⋃ a ∈ U, Set.Ici a

/-- Definitional unfolding of `MetricModalLogic.upset`. -/
theorem upset_def (U : Set W) : upset U = ⋃ a ∈ U, Set.Ici a := rfl

@[simp, grind =]
theorem mem_upset {U : Set W} {b : W} : b ∈ upset U ↔ ∃ a ∈ U, a ≤ b := by
  simp [upset]

@[simp, grind =]
theorem upset_singleton (a : W) : upset ({a} : Set W) = Set.Ici a := by
  simp [upset]

/-- The downward closure (downset) of a set `U` in a preorder `W`. -/
def downset (U : Set W) : Set W := ⋃ a ∈ U, Set.Iic a

/-- Definitional unfolding of `MetricModalLogic.downset`. -/
theorem downset_def (U : Set W) : downset U = ⋃ a ∈ U, Set.Iic a := rfl

@[simp, grind =]
theorem mem_downset {U : Set W} {b : W} : b ∈ downset U ↔ ∃ a ∈ U, b ≤ a := by
  simp [downset]

@[simp, grind =]
theorem downset_singleton (a : W) : downset ({a} : Set W) = Set.Iic a := by
  simp [downset]

/-- The cluster (antisymmetry equivalence class) of an element `a` in a preorder `W`. -/
def cluster (a : W) : Set W := {b : W | a ≤ b ∧ b ≤ a}

/-- Definitional unfolding of `MetricModalLogic.cluster`. -/
theorem cluster_def (a : W) : cluster a = {b : W | a ≤ b ∧ b ≤ a} := rfl

@[simp, grind =]
theorem mem_cluster {a b : W} : b ∈ cluster a ↔ a ≤ b ∧ b ≤ a := Iff.rfl

/-- Two elements belong to the same cluster if and only if they have the same image in the
skeleton `Antisymmetrization W (· ≤ ·)`. -/
theorem mem_cluster_iff_toAntisymmetrization_eq {a b : W} :
    b ∈ cluster a ↔ toAntisymmetrization (· ≤ ·) a = toAntisymmetrization (· ≤ ·) b := by
  simp [cluster, toAntisymmetrization_eq, AntisymmRel]

@[simp, grind =]
theorem upset_cluster (a : W) : upset (cluster a) = Set.Ici a := by
  ext b
  simp only [mem_upset, mem_cluster, Set.mem_Ici]
  exact ⟨fun ⟨c, ⟨hac, _⟩, hcb⟩ ↦ hac.trans hcb, fun hab ↦ ⟨a, ⟨le_rfl, le_rfl⟩, hab⟩⟩

end PreorderBasics

section Trees

/-- A partial order `P` is a (transitive) tree if it is rooted and every principal downset
`Set.Iic a` is a finite chain. -/
def IsTransTree (P : Type*) [PartialOrder P] : Prop :=
  (∃ r : P, ∀ x : P, r ≤ x) ∧
    ∀ a : P, (Set.Iic a).Finite ∧ ∀ x ∈ Set.Iic a, ∀ y ∈ Set.Iic a, x ≤ y ∨ y ≤ x

/-- Definitional unfolding of `MetricModalLogic.IsTransTree`. -/
theorem isTransTree_def (P : Type*) [PartialOrder P] :
    IsTransTree P ↔
      (∃ r : P, ∀ x : P, r ≤ x) ∧
        ∀ a : P, (Set.Iic a).Finite ∧ ∀ x ∈ Set.Iic a, ∀ y ∈ Set.Iic a, x ≤ y ∨ y ≤ x :=
  Iff.rfl

private lemma isTransTree_mp_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (h : IsTransTree P) : IsTransTree Q := by
  rcases h with ⟨⟨r, hr⟩, hchain⟩
  refine ⟨⟨e r, fun x ↦ ?_⟩, fun b ↦ ?_⟩
  · simpa only [OrderIso.apply_symm_apply] using e.map_rel_iff.mpr (hr (e.symm x))
  · obtain ⟨hfin, htot⟩ := hchain (e.symm b)
    have himg : Set.Iic b = e '' Set.Iic (e.symm b) := by
      ext z
      simp only [Set.mem_Iic, Set.mem_image]
      exact ⟨fun hz ↦ ⟨e.symm z, e.symm.monotone hz, e.apply_symm_apply z⟩,
        fun ⟨w, hw, hwz⟩ ↦ hwz ▸ e.le_symm_apply.mp hw⟩
    refine ⟨himg ▸ hfin.image e, fun x hx y hy ↦ ?_⟩
    rw [Set.mem_Iic] at hx hy
    exact (htot _ (e.symm.monotone hx) _ (e.symm.monotone hy)).imp
      e.symm.map_rel_iff.mp e.symm.map_rel_iff.mp

/-- An order isomorphism preserves `MetricModalLogic.IsTransTree`. -/
theorem isTransTree_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    IsTransTree P ↔ IsTransTree Q :=
  ⟨isTransTree_mp_of_orderIso e, isTransTree_mp_of_orderIso e.symm⟩

/-- A preorder `W` is a quasitree if its skeleton `Antisymmetrization W (· ≤ ·)` is a transitive
tree. -/
def IsQuasitree (W : Type*) [Preorder W] : Prop :=
  IsTransTree (Antisymmetrization W (· ≤ ·))

/-- Definitional unfolding of `MetricModalLogic.IsQuasitree`. -/
theorem isQuasitree_def (W : Type*) [Preorder W] :
    IsQuasitree W ↔ IsTransTree (Antisymmetrization W (· ≤ ·)) :=
  Iff.rfl

/-- Characterization of finite quasitrees directly on the preorder `W`: `W` has a root (minimum
element) and every principal downset is a chain in the preorder sense. -/
theorem isQuasitree_iff_of_finite {W : Type*} [Preorder W] [Finite W] :
    IsQuasitree W ↔
      (∃ r : W, ∀ x : W, r ≤ x) ∧ ∀ a x y : W, x ≤ a → y ≤ a → x ≤ y ∨ y ≤ x := by
  have hfin_anti : Finite (Antisymmetrization W (· ≤ ·)) := finite_antisymmetrization
  rw [isQuasitree_def, isTransTree_def]
  constructor
  · rintro ⟨⟨r₀, hr₀⟩, hchain⟩
    induction r₀ using Antisymmetrization.induction_on with | _ r
    refine ⟨⟨r, fun x ↦ ?_⟩, fun a x y hxa hya ↦ ?_⟩
    · exact toAntisymmetrization_le_toAntisymmetrization_iff.mp (hr₀ (toAntisymmetrization _ x))
    · have hxy := (hchain (toAntisymmetrization _ a)).2
        (toAntisymmetrization _ x) (toAntisymmetrization_mono hxa)
        (toAntisymmetrization _ y) (toAntisymmetrization_mono hya)
      simpa only [toAntisymmetrization_le_toAntisymmetrization_iff] using hxy
  · rintro ⟨⟨r, hr⟩, hchain⟩
    refine ⟨⟨toAntisymmetrization _ r, fun q ↦ ?_⟩, fun a ↦ ⟨Set.toFinite _, fun x hx y hy ↦ ?_⟩⟩
    · induction q using Antisymmetrization.induction_on with | _ x
      exact toAntisymmetrization_mono (hr x)
    · induction a using Antisymmetrization.induction_on with | _ a₀
      induction x using Antisymmetrization.induction_on with | _ x₀
      induction y using Antisymmetrization.induction_on with | _ y₀
      rw [Set.mem_Iic, toAntisymmetrization_le_toAntisymmetrization_iff] at hx hy
      simpa only [toAntisymmetrization_le_toAntisymmetrization_iff] using hchain a₀ x₀ y₀ hx hy

private def antisymmetrizationOrderIso {W₁ W₂ : Type*} [Preorder W₁] [Preorder W₂]
    (e : W₁ ≃o W₂) :
    Antisymmetrization W₁ (· ≤ ·) ≃o Antisymmetrization W₂ (· ≤ ·) where
  toFun := OrderHom.antisymmetrization ⟨e, e.monotone⟩
  invFun := OrderHom.antisymmetrization ⟨e.symm, e.symm.monotone⟩
  left_inv q := by
    induction q using Antisymmetrization.induction_on with | _ x
    simp [OrderHom.antisymmetrization_apply_mk]
  right_inv q := by
    induction q using Antisymmetrization.induction_on with | _ y
    simp [OrderHom.antisymmetrization_apply_mk]
  map_rel_iff' {a b} := by
    induction a using Antisymmetrization.induction_on with | _ x
    induction b using Antisymmetrization.induction_on with | _ y
    change OrderHom.antisymmetrization ⟨e, e.monotone⟩ (toAntisymmetrization _ x) ≤
      OrderHom.antisymmetrization ⟨e, e.monotone⟩ (toAntisymmetrization _ y) ↔ x ≤ y
    rw [OrderHom.antisymmetrization_apply_mk, OrderHom.antisymmetrization_apply_mk]
    simp [toAntisymmetrization_le_toAntisymmetrization_iff]

/-- An order isomorphism preserves `MetricModalLogic.IsQuasitree`. -/
theorem isQuasitree_iff_of_orderIso {W₁ W₂ : Type*} [Preorder W₁] [Preorder W₂] (e : W₁ ≃o W₂) :
    IsQuasitree W₁ ↔ IsQuasitree W₂ :=
  isTransTree_iff_of_orderIso (antisymmetrizationOrderIso e)

end Trees

/-! ### Non-trivial loops and quasiparks -/

section QuasiparkDefs

/-- Symmetric covering adjacency in a partial order: `x ⋖ y` or `y ⋖ x`. -/
def covAdj {P : Type*} [PartialOrder P] (x y : P) : Prop :=
  x ⋖ y ∨ y ⋖ x

/-- Definitional unfolding of `MetricModalLogic.covAdj`. -/
theorem covAdj_def {P : Type*} [PartialOrder P] (x y : P) :
    covAdj x y ↔ x ⋖ y ∨ y ⋖ x :=
  Iff.rfl

/-- `MetricModalLogic.covAdj` is symmetric. -/
theorem covAdj_symm {P : Type*} [PartialOrder P] {x y : P} (h : covAdj x y) : covAdj y x :=
  h.symm

/-- `MetricModalLogic.covAdj` is symmetric as a logical equivalence. -/
theorem covAdj_comm {P : Type*} [PartialOrder P] (x y : P) : covAdj x y ↔ covAdj y x :=
  or_comm

@[simp]
theorem covAdj_self {P : Type*} [PartialOrder P] (x : P) : ¬ covAdj x x := by
  simp [covAdj]

/-- `MetricModalLogic.covAdj` is the adjacency relation of `SimpleGraph.hasse P`. -/
theorem covAdj_iff_hasse_adj {P : Type*} [PartialOrder P] (x y : P) :
    covAdj x y ↔ (SimpleGraph.hasse P).Adj x y :=
  Iff.rfl

/-- A partial order `P` has a non-trivial loop if there is a simple undirected covering cycle of
length `n ≥ 3` in `P`. -/
def HasNontrivialLoop (P : Type*) [PartialOrder P] : Prop :=
  ∃ (n : ℕ) (_ : 3 ≤ n) (c : Fin n → P),
    Function.Injective c ∧
      ∀ i : Fin n, covAdj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)

/-- Definitional unfolding of `MetricModalLogic.HasNontrivialLoop`. -/
theorem hasNontrivialLoop_def (P : Type*) [PartialOrder P] :
    HasNontrivialLoop P ↔
      ∃ (n : ℕ) (_ : 3 ≤ n) (c : Fin n → P),
        Function.Injective c ∧
          ∀ i : Fin n, covAdj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) :=
  Iff.rfl

/-- A partial order has no non-trivial covering loops if and only if its Hasse diagram is
acyclic. -/
theorem not_hasNontrivialLoop_iff_isAcyclic {P : Type*} [PartialOrder P] :
    ¬ HasNontrivialLoop P ↔ (SimpleGraph.hasse P).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph, hasNontrivialLoop_def]
  constructor
  · intro h n hn hle
    obtain ⟨f⟩ := hle
    refine h ⟨n, hn, f, f.injective', fun i ↦ ?_⟩
    let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hj : (j - i).val = 1 := by
      rcases show i.val + 1 < n ∨ i.val + 1 = n by omega with hlt | heq
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp [j]; rw [Nat.mod_eq_of_lt hlt]; omega))]
        dsimp [j]; rw [Nat.mod_eq_of_lt hlt]; omega
      · have hval : j.val = 0 := by simp [j, heq]
        have hilt : j < i := Fin.lt_def.mpr (by omega)
        rw [Fin.coe_sub_iff_lt.mpr hilt, hval]; omega
    exact (covAdj_iff_hasse_adj _ _).mpr
      (f.toHom.map_rel (SimpleGraph.cycleGraph_adj'.mpr (Or.inr hj)))
  · rintro h ⟨n, hn, c, hinj, hadj⟩
    refine h n hn ⟨⟨⟨c, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
    rw [SimpleGraph.cycleGraph_adj'] at hab
    have step : ∀ u v : Fin n, (v - u).val = 1 → (SimpleGraph.hasse P).Adj (c u) (c v) := by
      intro u v huv
      have hv : v = ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        ext
        rcases lt_or_ge v.val u.val with hlt | hge
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at huv
          have h1 : u.val = n - 1 := by omega
          have h2 : v.val = 0 := by omega
          simp only [h2, h1, show n - 1 + 1 = n by omega, Nat.mod_self]
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at huv
          have hlt2 : u.val + 1 < n := by omega
          simp only [Nat.mod_eq_of_lt hlt2]; omega
      rw [hv]
      exact (covAdj_iff_hasse_adj _ _).mp (hadj u)
    rcases hab with hba | hab'
    · exact (step b a hba).symm
    · exact step a b hab'

private lemma orderIso_covBy_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (x y : P) : e x ⋖ e y ↔ x ⋖ y := by
  refine ⟨fun ⟨hlt, hbet⟩ ↦ ⟨e.lt_iff_lt.mp hlt, fun z hxz hzy ↦
      hbet (e.lt_iff_lt.mpr hxz) (e.lt_iff_lt.mpr hzy)⟩,
    fun ⟨hlt, hbet⟩ ↦ ⟨e.lt_iff_lt.mpr hlt, fun z hxz hzy ↦ ?_⟩⟩
  exact hbet (e.lt_iff_lt.mp (by rw [e.apply_symm_apply z]; exact hxz))
    (e.lt_iff_lt.mp (by rw [e.apply_symm_apply z]; exact hzy))

private lemma hasNontrivialLoop_mp_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (h : HasNontrivialLoop P) : HasNontrivialLoop Q := by
  have he : ∀ x y : P, covAdj (e x) (e y) ↔ covAdj x y := fun x y ↦ by
    simp only [covAdj, orderIso_covBy_iff]
  rcases h with ⟨n, hn, c, hinj, hadj⟩
  exact ⟨n, hn, e ∘ c, e.injective.comp hinj, fun i ↦ (he _ _).mpr (hadj i)⟩

/-- An order isomorphism preserves `MetricModalLogic.HasNontrivialLoop`. -/
theorem hasNontrivialLoop_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : HasNontrivialLoop P ↔ HasNontrivialLoop Q :=
  ⟨hasNontrivialLoop_mp_of_orderIso e, hasNontrivialLoop_mp_of_orderIso e.symm⟩

/-- A preorder `W` is a quasipark if it is finite, its skeleton has no non-trivial covering loops,
and its minimal clusters can be linearly ordered `c 0, ..., c (n - 1)` so that `upset (c i)` meets
`upset (c j)` if and only if `|i - j| ≤ 1`. -/
def IsQuasipark (W : Type*) [Preorder W] : Prop :=
  Finite W ∧ ¬ HasNontrivialLoop (Antisymmetrization W (· ≤ ·)) ∧
    ∃ (n : ℕ) (c : Fin n → Antisymmetrization W (· ≤ ·)),
      Function.Injective c ∧ Set.range c = {x | IsMin x} ∧
        ∀ i j : Fin n,
          (Set.Ici (c i) ∩ Set.Ici (c j)).Nonempty ↔
            Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 1

/-- Definitional unfolding of `MetricModalLogic.IsQuasipark`. -/
theorem isQuasipark_def (W : Type*) [Preorder W] :
    IsQuasipark W ↔
      Finite W ∧ ¬ HasNontrivialLoop (Antisymmetrization W (· ≤ ·)) ∧
        ∃ (n : ℕ) (c : Fin n → Antisymmetrization W (· ≤ ·)),
          Function.Injective c ∧ Set.range c = {x | IsMin x} ∧
            ∀ i j : Fin n,
              (Set.Ici (c i) ∩ Set.Ici (c j)).Nonempty ↔
                Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 1 :=
  Iff.rfl

private lemma isQuasipark_mp_of_orderIso {W₁ W₂ : Type*} [Preorder W₁] [Preorder W₂]
    (e : W₁ ≃o W₂) (h : IsQuasipark W₁) : IsQuasipark W₂ := by
  let φ := antisymmetrizationOrderIso e
  rcases h with ⟨hfin, hloop, n, c, hinj, hrange, hci⟩
  have hmin : ∀ x, IsMin (φ x) ↔ IsMin x := fun x ↦
    ⟨fun hm y hy ↦ φ.map_rel_iff.mp (hm (φ.monotone hy)),
      fun hm y hy ↦ φ.le_symm_apply.mp (hm (φ.symm_apply_le.mpr hy))⟩
  refine ⟨Finite.of_equiv W₁ e.toEquiv,
    fun h' ↦ hloop ((hasNontrivialLoop_iff_of_orderIso φ).mpr h'), n, φ ∘ c,
    φ.injective.comp hinj, ?_, fun i j ↦ ?_⟩
  · ext y
    simp only [Set.mem_range, Function.comp_apply, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hmin]
      have hmem : c i ∈ Set.range c := ⟨i, rfl⟩
      rwa [hrange] at hmem
    · intro hy
      have hmem : φ.symm y ∈ {x | IsMin x} := (hmin _).mp (by simpa using hy)
      rw [← hrange] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, by rw [hi, OrderIso.apply_symm_apply]⟩
  · rw [← hci i j]
    exact ⟨fun ⟨z, hzi, hzj⟩ ↦ ⟨φ.symm z, φ.le_symm_apply.mpr hzi, φ.le_symm_apply.mpr hzj⟩,
      fun ⟨z, hzi, hzj⟩ ↦ ⟨φ z, φ.monotone hzi, φ.monotone hzj⟩⟩

/-- An order isomorphism preserves `MetricModalLogic.IsQuasipark`. -/
theorem isQuasipark_iff_of_orderIso {W₁ W₂ : Type*} [Preorder W₁] [Preorder W₂] (e : W₁ ≃o W₂) :
    IsQuasipark W₁ ↔ IsQuasipark W₂ :=
  ⟨isQuasipark_mp_of_orderIso e, isQuasipark_mp_of_orderIso e.symm⟩

end QuasiparkDefs

/-! ### Properties of frames for `S4UC_{<1}` -/

section S4UC1Properties

variable {W : Type*} [Preorder W] {S : W → W → Prop}

/-- In a frame satisfying the `S4UC_{<1}` conditions, the specialization preorder is contained in
the distance relation `S`. -/
theorem le_imp_rel_of_s4uc1 (hrefl : ∀ a, S a a) (hcomp : ∀ a b c, S a b → b ≤ c → S a c)
    {a b : W} (hab : a ≤ b) : S a b :=
  hcomp a a b (hrefl a) hab

/-- In a frame satisfying the `S4UC_{<1}` conditions, every principal upset is an `S`-clique. -/
theorem upset_isClique_of_s4uc1 (hrefl : ∀ a, S a a) (hsymm : ∀ a b, S a b → S b a)
    (hcomp : ∀ a b c, S a b → b ≤ c → S a c) {a b c : W} (hab : a ≤ b) (hac : a ≤ c) : S b c :=
  hcomp b a c (hsymm a b (le_imp_rel_of_s4uc1 hrefl hcomp hab)) hac

/-- In a frame satisfying the `S4UC_{<1}` conditions, `S` is upward monotone in both arguments
with respect to the preorder. -/
theorem rel_mono_of_s4uc1 (hsymm : ∀ a b, S a b → S b a) (hcomp : ∀ a b c, S a b → b ≤ c → S a c)
    {a a' b b' : W} (haa' : a ≤ a') (hbb' : b ≤ b') (hab : S a b) : S a' b' :=
  hcomp a' b b' (hsymm b a' (hcomp b a a' (hsymm a b hab) haa')) hbb'

end S4UC1Properties

/-! ### Hasse-forest unique-path theory and basic properties of quasiparks -/

section QuasiparkBasic

/-- In any finite partial order `P`, if `u ≤ v` then there exists a simple path in
`SimpleGraph.hasse P` from `u` to `v` whose vertices all lie in `Set.Icc u v`. -/
theorem exists_covBy_walk_of_le {P : Type*} [PartialOrder P] [Finite P] {u v : P} (huv : u ≤ v) :
    ∃ p : (SimpleGraph.hasse P).Walk u v, p.IsPath ∧ ∀ z ∈ p.support, u ≤ z ∧ z ≤ v := by
  classical
  have hwf : WellFounded (· < · : P → P → Prop) :=
    WellFounded.wellFounded_iff_has_min.mpr fun s hs ↦ by
      obtain ⟨m, hm, hmmin⟩ := (Set.toFinite s).exists_minimal hs
      exact ⟨m, hm, fun x hx hxm ↦ hxm.not_ge (hmmin hx hxm.le)⟩
  induction v using hwf.induction generalizing u with
  | h v ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact ⟨.nil, .nil, fun z hz ↦ (by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz
        exact ⟨le_rfl, le_rfl⟩)⟩
    · have hSfin : (Set.Ico u v).Finite := Set.toFinite _
      obtain ⟨z, ⟨huz, hzv⟩, hzmax⟩ := hSfin.exists_maximal ⟨u, le_rfl, hlt⟩
      have hcov : z ⋖ v := ⟨hzv, fun w hzw hwv ↦
        hzw.not_ge (hzmax ⟨huz.trans hzw.le, hwv⟩ hzw.le)⟩
      obtain ⟨p, hp, hpbd⟩ := ih z hzv huz
      have hz_not_mem : v ∉ p.support := fun hmem ↦ (hpbd v hmem).2.not_gt hzv
      refine ⟨p.concat (Or.inl hcov), hp.concat hz_not_mem (Or.inl hcov), fun w hw ↦ ?_⟩
      have hsupp : (p.concat (Or.inl hcov)).support = p.support ++ [v] :=
        SimpleGraph.Walk.support_concat p (Or.inl hcov)
      rw [hsupp, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact ⟨(hpbd w hw).1, (hpbd w hw).2.trans hzv.le⟩
      · exact ⟨huv, le_rfl⟩

/-- In a partial order with no non-trivial covering loops, any two simple paths in the Hasse
diagram with the same endpoints are equal. -/
theorem hasse_path_eq_of_not_hasNontrivialLoop {P : Type*} [PartialOrder P]
    (hloop : ¬ HasNontrivialLoop P) {u v : P} (p q : (SimpleGraph.hasse P).Walk u v)
    (hp : p.IsPath) (hq : q.IsPath) : p = q := by
  have hacyc : (SimpleGraph.hasse P).IsAcyclic := not_hasNontrivialLoop_iff_isAcyclic.mp hloop
  exact Subtype.ext_iff.mp ((hacyc.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)

private lemma walk_exists_inter_mem_support {P : Type*} [PartialOrder P] {a b x : P}
    (hax : a ≤ x) (s : (SimpleGraph.hasse P).Walk x b)
    (hs : ∀ z ∈ s.support, a ≤ z ∨ b ≤ z) :
    ∃ w ∈ s.support, a ≤ w ∧ b ≤ w := by
  induction s with
  | nil => exact ⟨_, SimpleGraph.Walk.start_mem_support _, hax, le_rfl⟩
  | @cons x y b hadj s' ih =>
    by_cases hbx : b ≤ x
    · exact ⟨x, SimpleGraph.Walk.start_mem_support _, hax, hbx⟩
    · have hay : a ≤ y := by
        rcases hadj with hxy | hyx
        · exact hax.trans hxy.le
        · rcases hs y (SimpleGraph.Walk.support_subset_support_cons _ _
              (SimpleGraph.Walk.start_mem_support s')) with hay | hby
          · exact hay
          · exact False.elim (hbx (hby.trans hyx.le))
      obtain ⟨w, hw, haw, hbw⟩ := ih hay fun z hz ↦
        hs z (SimpleGraph.Walk.support_subset_support_cons _ _ hz)
      exact ⟨w, SimpleGraph.Walk.support_subset_support_cons _ _ hw, haw, hbw⟩

private lemma exists_least_inter_ici_of_poset {P : Type*} [PartialOrder P] [Finite P]
    (hloop : ¬ HasNontrivialLoop P) {a b : P} (hne : (Set.Ici a ∩ Set.Ici b).Nonempty) :
    ∃ d ∈ Set.Ici a ∩ Set.Ici b, Set.Ici a ∩ Set.Ici b = Set.Ici d := by
  classical
  obtain ⟨d, hd, hdmin⟩ := (Set.toFinite (Set.Ici a ∩ Set.Ici b)).exists_minimal hne
  refine ⟨d, hd, ?_⟩
  ext u
  simp only [Set.mem_inter_iff, Set.mem_Ici]
  refine ⟨fun ⟨hau, hbu⟩ ↦ ?_, fun hdu ↦ ⟨hd.1.trans hdu, hd.2.trans hdu⟩⟩
  obtain ⟨pa, _, hpa_bd⟩ := exists_covBy_walk_of_le hd.1
  obtain ⟨pb, _, hpb_bd⟩ := exists_covBy_walk_of_le hd.2
  obtain ⟨qa, _, hqa_bd⟩ := exists_covBy_walk_of_le hau
  obtain ⟨qb, _, hqb_bd⟩ := exists_covBy_walk_of_le hbu
  let w₁ : (SimpleGraph.hasse P).Walk a b := pa.append pb.reverse
  let w₂ : (SimpleGraph.hasse P).Walk a b := qa.append qb.reverse
  have hpath_eq : w₁.toPath.1 = w₂.toPath.1 :=
    hasse_path_eq_of_not_hasNontrivialLoop hloop _ _ w₁.toPath.isPath w₂.toPath.isPath
  have hw₁_mem : ∀ z ∈ w₁.toPath.1.support, a ≤ z ∨ b ≤ z := by
    intro z hz
    have hz' := SimpleGraph.Walk.support_toPath_subset_support w₁ hz
    rw [SimpleGraph.Walk.support_append] at hz'
    rcases List.mem_append.mp hz' with hz1 | hz2
    · exact Or.inl (hpa_bd z hz1).1
    · rw [SimpleGraph.Walk.support_reverse, List.tail_reverse] at hz2
      exact Or.inr (hpb_bd z (List.mem_of_mem_dropLast (List.mem_reverse.mp hz2))).1
  obtain ⟨w, hw_mem, haw, hbw⟩ := walk_exists_inter_mem_support le_rfl w₁.toPath.1 hw₁_mem
  have hw_le_d : w ≤ d := by
    have hz' := SimpleGraph.Walk.support_toPath_subset_support w₁ hw_mem
    rw [SimpleGraph.Walk.support_append] at hz'
    rcases List.mem_append.mp hz' with hz1 | hz2
    · exact (hpa_bd w hz1).2
    · rw [SimpleGraph.Walk.support_reverse, List.tail_reverse] at hz2
      exact (hpb_bd w (List.mem_of_mem_dropLast (List.mem_reverse.mp hz2))).2
  have hw_le_u : w ≤ u := by
    have hz' := SimpleGraph.Walk.support_toPath_subset_support w₂ (hpath_eq ▸ hw_mem)
    rw [SimpleGraph.Walk.support_append] at hz'
    rcases List.mem_append.mp hz' with hz1 | hz2
    · exact (hqa_bd w hz1).2
    · rw [SimpleGraph.Walk.support_reverse, List.tail_reverse] at hz2
      exact (hqb_bd w (List.mem_of_mem_dropLast (List.mem_reverse.mp hz2))).2
  exact (hdmin ⟨haw, hbw⟩ hw_le_d).trans hw_le_u

private lemma append_isPath_of_bounds {P : Type*} [PartialOrder P] {a x b : P}
    {p₁ : (SimpleGraph.hasse P).Walk a x} {p₂ : (SimpleGraph.hasse P).Walk x b}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hp₁_bd : ∀ z ∈ p₁.support, a ≤ z ∧ z ≤ x)
    (hp₂_bd : ∀ z ∈ p₂.support, x ≤ z ∧ z ≤ b) :
    (p₁.append p₂).IsPath := by
  have hcons : x :: p₂.support.tail = p₂.support := by cases p₂ <;> simp
  have hp₂_nodup : (x :: p₂.support.tail).Nodup := hcons ▸ hp₂.support_nodup
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  refine List.Nodup.append hp₁.support_nodup hp₂_nodup.of_cons fun z hz1 hz2 ↦ ?_
  have hz2' : z ∈ p₂.support := hcons ▸ List.mem_cons_of_mem x hz2
  have hzx : z = x := le_antisymm (hp₁_bd z hz1).2 (hp₂_bd z hz2').1
  subst hzx
  exact (List.nodup_cons.mp hp₂_nodup).1 hz2

/-- In a quasipark `W`, every principal upset `Set.Ici a` is a quasitree. -/
theorem IsQuasipark.isQuasitree_ici {W : Type*} [Preorder W] (hQ : IsQuasipark W) (a : W) :
    IsQuasitree {x : W // a ≤ x} := by
  have hfin : Finite W := hQ.1
  have hfin_anti : Finite (Antisymmetrization W (· ≤ ·)) := finite_antisymmetrization
  have hloop : ¬ HasNontrivialLoop (Antisymmetrization W (· ≤ ·)) := hQ.2.1
  rw [isQuasitree_iff_of_finite]
  refine ⟨⟨⟨a, le_rfl⟩, fun x ↦ x.2⟩, fun b x y hxb hyb ↦ ?_⟩
  let x₀ := toAntisymmetrization (· ≤ ·) x.1
  obtain ⟨p₁, hp₁, hp₁_bd⟩ := exists_covBy_walk_of_le (toAntisymmetrization_mono x.2)
  obtain ⟨p₂, hp₂, hp₂_bd⟩ :=
    exists_covBy_walk_of_le (toAntisymmetrization_mono (show x.1 ≤ b.1 from hxb))
  obtain ⟨q₁, hq₁, hq₁_bd⟩ := exists_covBy_walk_of_le (toAntisymmetrization_mono y.2)
  obtain ⟨q₂, hq₂, hq₂_bd⟩ :=
    exists_covBy_walk_of_le (toAntisymmetrization_mono (show y.1 ≤ b.1 from hyb))
  have hp_path := append_isPath_of_bounds hp₁ hp₂ hp₁_bd hp₂_bd
  have hq_path := append_isPath_of_bounds hq₁ hq₂ hq₁_bd hq₂_bd
  have heq := hasse_path_eq_of_not_hasNontrivialLoop hloop _ _ hp_path hq_path
  have hx_mem : x₀ ∈ (q₁.append q₂).support := by
    rw [← heq, SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support p₁)
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hx_mem
  rcases hx_mem with hx_mem1 | hx_mem2
  · left
    exact toAntisymmetrization_le_toAntisymmetrization_iff.mp (hq₁_bd x₀ hx_mem1).2
  · right
    exact toAntisymmetrization_le_toAntisymmetrization_iff.mp
      (hq₂_bd x₀ (List.mem_of_mem_tail hx_mem2)).1

/-- In a quasipark `W`, any nonempty intersection of two principal upsets `Set.Ici a ∩ Set.Ici b`
is again a principal upset `Set.Ici d` for some `d ∈ Set.Ici a ∩ Set.Ici b`. -/
theorem IsQuasipark.exists_least_inter_ici {W : Type*} [Preorder W] (hQ : IsQuasipark W)
    {a b : W} (hne : (Set.Ici a ∩ Set.Ici b).Nonempty) :
    ∃ d ∈ Set.Ici a ∩ Set.Ici b, Set.Ici a ∩ Set.Ici b = Set.Ici d := by
  have hfin : Finite W := hQ.1
  have hfin_anti : Finite (Antisymmetrization W (· ≤ ·)) := finite_antisymmetrization
  have hloop : ¬ HasNontrivialLoop (Antisymmetrization W (· ≤ ·)) := hQ.2.1
  obtain ⟨w, hwa, hwb⟩ := hne
  have hne₀ : (Set.Ici (toAntisymmetrization (· ≤ ·) a) ∩
      Set.Ici (toAntisymmetrization (· ≤ ·) b)).Nonempty :=
    ⟨toAntisymmetrization _ w, toAntisymmetrization_mono hwa, toAntisymmetrization_mono hwb⟩
  obtain ⟨d₀, hd₀, hd₀_eq⟩ := exists_least_inter_ici_of_poset hloop hne₀
  induction d₀ using Antisymmetrization.induction_on with | _ d
  refine ⟨d, ⟨toAntisymmetrization_le_toAntisymmetrization_iff.mp hd₀.1,
      toAntisymmetrization_le_toAntisymmetrization_iff.mp hd₀.2⟩, ?_⟩
  ext u
  have hu := Set.ext_iff.mp hd₀_eq (toAntisymmetrization _ u)
  simpa only [Set.mem_inter_iff, Set.mem_Ici, toAntisymmetrization_le_toAntisymmetrization_iff]
    using hu

/-- In a quasipark `W`, any nonempty intersection of two principal upsets `Set.Ici a ∩ Set.Ici b`
is a quasitree. -/
theorem IsQuasipark.isQuasitree_inter_ici {W : Type*} [Preorder W] (hQ : IsQuasipark W)
    {a b : W} (hne : (Set.Ici a ∩ Set.Ici b).Nonempty) :
    IsQuasitree {x : W // a ≤ x ∧ b ≤ x} := by
  obtain ⟨d, _, hdeq⟩ := hQ.exists_least_inter_ici hne
  have heq : ∀ x : W, (a ≤ x ∧ b ≤ x) ↔ d ≤ x := fun x ↦ by
    simpa only [Set.mem_inter_iff, Set.mem_Ici] using Set.ext_iff.mp hdeq x
  let e : {x : W // a ≤ x ∧ b ≤ x} ≃o {x : W // d ≤ x} :=
    { toFun := fun x ↦ ⟨x.1, (heq x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (heq x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact (isQuasitree_iff_of_orderIso e).mpr (hQ.isQuasitree_ici d)

end QuasiparkBasic

/-! ### Shehtman (1999) Lemma 13: Quasipark p-morphic preimages -/

section ShehtmanPreimage

private lemma reflTransGen_exists_chain {X : Type*} {R : X → X → Prop} {a y : X}
    (h : Relation.ReflTransGen R a y) :
    ∃ seg : List X, (a :: seg).IsChain R ∧ (a :: seg).getLast (List.cons_ne_nil a seg) = y := by
  induction h with
  | refl => exact ⟨[], .singleton a, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨seg, hchain, hlast⟩ := ih
    refine ⟨seg ++ [c], ?_, by simp⟩
    rw [← List.cons_append]
    exact hchain.append (.singleton c) fun u hu v hv ↦ by
      simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil a seg), Option.mem_def,
        Option.some.injEq] at hu
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
      subst hu hv
      exact hlast ▸ hbc

private lemma exists_surjective_walk {X : Type*} [Finite X] [Nonempty X] {R : X → X → Prop}
    (hconn : ∀ x y : X, Relation.ReflTransGen R x y) :
    ∃ (n : ℕ) (_ : 0 < n) (x : Fin n → X),
      Function.Surjective x ∧
        ∀ j : Fin (n - 1), R (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩) := by
  classical
  obtain ⟨targets, _, hmem_all⟩ := Finite.exists_univ_list X
  let x₀ : X := Classical.arbitrary X
  have extend : ∀ (ts : List X) (acc : List X) (hne : acc ≠ []),
      acc.IsChain R →
      ∃ L : List X, ∃ _ : L ≠ [], L.IsChain R ∧ (∀ z ∈ acc, z ∈ L) ∧ (∀ z ∈ ts, z ∈ L) := by
    intro ts
    induction ts with
    | nil =>
      intro acc hne hc
      exact ⟨acc, hne, hc, fun _ hz ↦ hz, fun _ hz ↦ by simp at hz⟩
    | cons t ts ih =>
      intro acc hne hc
      obtain ⟨seg, hseg_chain, hseg_last⟩ := reflTransGen_exists_chain (hconn (acc.getLast hne) t)
      let acc' := acc ++ seg
      have hne' : acc' ≠ [] := by simp [acc', hne]
      have hchain' : acc'.IsChain R := by
        cases seg with
        | nil => simpa [acc'] using hc
        | cons s ss =>
          rw [List.isChain_cons] at hseg_chain
          refine hc.append hseg_chain.2 fun u hu v hv ↦ ?_
          rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hu
          rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
          subst hu hv
          exact hseg_chain.1 s rfl
      have ht_in : t ∈ acc' := by
        cases seg with
        | nil =>
          simp only [List.getLast_singleton] at hseg_last
          simpa [acc', hseg_last] using List.getLast_mem hne
        | cons s ss =>
          have hmem : t ∈ acc.getLast hne :: s :: ss := hseg_last ▸ List.getLast_mem _
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | hm
          · exact List.mem_append_left _ (List.getLast_mem hne)
          · exact List.mem_append_right _ hm
      obtain ⟨L, hLne, hLchain, hLacc', hLts⟩ := ih acc' hne' hchain'
      refine ⟨L, hLne, hLchain, fun z hz ↦ hLacc' z (List.mem_append_left _ hz), fun z hz ↦ ?_⟩
      rw [List.mem_cons] at hz
      rcases hz with hzt | hz
      · exact hzt ▸ hLacc' t ht_in
      · exact hLts z hz
  obtain ⟨L, hLne, hLchain, _, hLall⟩ := extend targets [x₀] (by simp) (.singleton x₀)
  refine ⟨L.length, List.length_pos_of_ne_nil hLne, fun i ↦ L[i], fun y ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hLall y (hmem_all y))
    exact ⟨⟨k, hk⟩, rfl⟩
  · exact (List.isChain_iff_getElem.mp hLchain) j.val (by omega)

private inductive QuasiparkSkel {X : Type*} [Preorder X] {n : ℕ}
    (x : Fin n → X) (b : Fin (n - 1) → X)
  | root (i : Fin n) : QuasiparkSkel x b
  | branch (i : Fin n) (l : List (Antisymmetrization X (· ≤ ·)))
      (hc : l.IsChain (· < ·)) (hl : 2 ≤ l.length)
      (hh : l.head? = some (toAntisymmetrization (· ≤ ·) (x i))) : QuasiparkSkel x b
  | bridge (j : Fin (n - 1)) (l : List (Antisymmetrization X (· ≤ ·)))
      (hc : l.IsChain (· < ·)) (hl : 1 ≤ l.length)
      (hh : l.head? = some (toAntisymmetrization (· ≤ ·) (b j))) : QuasiparkSkel x b

private def QuasiparkSkel.le {X : Type*} [Preorder X] {n : ℕ}
    {x : Fin n → X} {b : Fin (n - 1) → X} : QuasiparkSkel x b → QuasiparkSkel x b → Prop
  | .root i, .root i' => i = i'
  | .root i, .branch i' _ _ _ _ => i = i'
  | .root i, .bridge j _ _ _ _ => i.val = j.val ∨ i.val = j.val + 1
  | .branch i l _ _ _, .branch i' l' _ _ _ => i = i' ∧ l <+: l'
  | .bridge j l _ _ _, .bridge j' l' _ _ _ => j = j' ∧ l <+: l'
  | _, _ => False

private instance QuasiparkSkel.instPartialOrder {X : Type*} [Preorder X] {n : ℕ}
    {x : Fin n → X} {b : Fin (n - 1) → X} : PartialOrder (QuasiparkSkel x b) where
  le := QuasiparkSkel.le
  le_refl q := by cases q <;> simp [QuasiparkSkel.le]
  le_trans p q r hpq hqr := by
    cases p with
    | root i =>
      cases q with
      | root i' => obtain rfl : i = i' := hpq; exact hqr
      | branch i' _ _ _ _ =>
        obtain rfl : i = i' := hpq
        cases r with
        | root _ => exact False.elim hqr
        | branch _ _ _ _ _ => exact hqr.1
        | bridge _ _ _ _ _ => exact False.elim hqr
      | bridge j _ _ _ _ =>
        cases r with
        | root _ => exact False.elim hqr
        | branch _ _ _ _ _ => exact False.elim hqr
        | bridge _ _ _ _ _ => obtain ⟨rfl, _⟩ := hqr; exact hpq
    | branch i l _ _ _ =>
      cases q with
      | root _ => exact False.elim hpq
      | branch i' l' _ _ _ =>
        obtain ⟨rfl, h1⟩ := hpq
        cases r with
        | root _ => exact False.elim hqr
        | branch i'' l'' _ _ _ => obtain ⟨rfl, h2⟩ := hqr; exact ⟨rfl, h1.trans h2⟩
        | bridge _ _ _ _ _ => exact False.elim hqr
      | bridge _ _ _ _ _ => exact False.elim hpq
    | bridge j l _ _ _ =>
      cases q with
      | root _ => exact False.elim hpq
      | branch _ _ _ _ _ => exact False.elim hpq
      | bridge j' l' _ _ _ =>
        obtain ⟨rfl, h1⟩ := hpq
        cases r with
        | root _ => exact False.elim hqr
        | branch _ _ _ _ _ => exact False.elim hqr
        | bridge j'' l'' _ _ _ => obtain ⟨rfl, h2⟩ := hqr; exact ⟨rfl, h1.trans h2⟩
  le_antisymm p q hpq hqp := by
    cases p with
    | root i =>
      cases q with
      | root i' => obtain rfl : i = i' := hpq; rfl
      | branch _ _ _ _ _ => exact False.elim hqp
      | bridge _ _ _ _ _ => exact False.elim hqp
    | branch i l _ _ _ =>
      cases q with
      | root _ => exact False.elim hpq
      | branch i' l' _ _ _ =>
        obtain ⟨rfl, h1⟩ := hpq
        obtain ⟨_, h2⟩ := hqp
        obtain rfl := h1.eq_of_length (le_antisymm h1.length_le h2.length_le)
        rfl
      | bridge _ _ _ _ _ => exact False.elim hpq
    | bridge j l _ _ _ =>
      cases q with
      | root _ => exact False.elim hpq
      | branch _ _ _ _ _ => exact False.elim hpq
      | bridge j' l' _ _ _ =>
        obtain ⟨rfl, h1⟩ := hpq
        obtain ⟨_, h2⟩ := hqp
        obtain rfl := h1.eq_of_length (le_antisymm h1.length_le h2.length_le)
        rfl

private lemma list_isChain_lt_nodup {α : Type*} [Preorder α] {l : List α}
    (hc : l.IsChain (· < ·)) : l.Nodup :=
  ((List.isChain_iff_pairwise.mp hc).imp fun h ↦ ne_of_lt h).nodup

private lemma list_isChain_lt_head_le_getLast {α : Type*} [Preorder α] {l : List α}
    (hc : l.IsChain (· < ·)) (hne : l ≠ []) : l.head hne ≤ l.getLast hne := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    cases t with
    | nil => exact le_rfl
    | cons b t' =>
      have hp : (a :: b :: t').Pairwise (· < ·) := List.isChain_iff_pairwise.mp hc
      exact (List.rel_of_pairwise_cons hp (List.getLast_mem (List.cons_ne_nil b t'))).le

private lemma list_isChain_lt_getLast_le_of_prefix {α : Type*} [Preorder α] {l₁ l₂ : List α}
    (hc₂ : l₂.IsChain (· < ·)) (hp : l₁ <+: l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    l₁.getLast h₁ ≤ l₂.getLast h₂ := by
  obtain ⟨t, rfl⟩ := hp
  cases t with
  | nil => simp
  | cons c cs =>
    have hp₂ : (l₁ ++ c :: cs).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hc₂
    have hmem : (c :: cs).getLast (List.cons_ne_nil c cs) ∈ c :: cs := List.getLast_mem _
    have hlt := (List.pairwise_append.mp hp₂).2.2 _ (List.getLast_mem h₁) _ hmem
    simpa [List.getLast_append_of_ne_nil h₂ (List.cons_ne_nil c cs)] using hlt.le

private lemma list_isPrefix_dropLast {α : Type*} {l₁ l₂ : List α}
    (hp : l₁ <+: l₂) (hne : l₁ ≠ l₂) : l₁ <+: l₂.dropLast := by
  have hlt : l₁.length < l₂.length :=
    Nat.lt_of_le_of_ne hp.length_le fun h ↦ hne (hp.eq_of_length h)
  have ht := hp.take (l₂.length - 1)
  rwa [List.take_of_length_le (by omega), ← List.dropLast_eq_take] at ht

private def QuasiparkSkel.target {X : Type*} [Preorder X] {n : ℕ}
    {x : Fin n → X} {b : Fin (n - 1) → X} :
    QuasiparkSkel x b → Antisymmetrization X (· ≤ ·)
  | .root i => toAntisymmetrization (· ≤ ·) (x i)
  | .branch _ l _ hl _ => l.getLast (List.ne_nil_of_length_pos (by omega))
  | .bridge _ l _ hl _ => l.getLast (List.ne_nil_of_length_pos (by omega))

private def QuasiparkSkel.depth {X : Type*} [Preorder X] {n : ℕ}
    {x : Fin n → X} {b : Fin (n - 1) → X} : QuasiparkSkel x b → ℕ
  | .root _ => 0
  | .branch _ l _ _ _ => l.length
  | .bridge _ l _ _ _ => l.length

private def QuasiparkSkel.spine {X : Type*} [Preorder X] {n : ℕ}
    {x : Fin n → X} {b : Fin (n - 1) → X} : QuasiparkSkel x b → ℕ
  | .root i => 2 * i.val
  | .branch i _ _ _ _ => 2 * i.val
  | .bridge j _ _ _ _ => 2 * j.val + 1

private lemma quasiparkSkel_lt_depth_lt {X : Type*} [Preorder X] {n : ℕ}
    {x : Fin n → X} {b : Fin (n - 1) → X} {p q : QuasiparkSkel x b} (hpq : p < q) :
    p.depth < q.depth := by
  rcases hpq with ⟨hle, hnle⟩
  cases p with
  | root i =>
    cases q with
    | root _ => exact False.elim (hnle hle.symm)
    | branch _ _ _ hl _ => simp only [QuasiparkSkel.depth]; omega
    | bridge _ _ _ hl _ => simp only [QuasiparkSkel.depth]; omega
  | branch _ l _ _ _ =>
    cases q with
    | root _ => exact False.elim hle
    | branch _ l' _ _ _ =>
      rcases hle with ⟨rfl, hp⟩
      have hne : l ≠ l' := fun h ↦ hnle ⟨rfl, h ▸ List.prefix_rfl⟩
      exact Nat.lt_of_le_of_ne hp.length_le fun hlen ↦ hne (hp.eq_of_length hlen)
    | bridge _ _ _ _ _ => exact False.elim hle
  | bridge _ l _ _ _ =>
    cases q with
    | root _ => exact False.elim hle
    | branch _ _ _ _ _ => exact False.elim hle
    | bridge _ l' _ _ _ =>
      rcases hle with ⟨rfl, hp⟩
      have hne : l ≠ l' := fun h ↦ hnle ⟨rfl, h ▸ List.prefix_rfl⟩
      exact Nat.lt_of_le_of_ne hp.length_le fun hlen ↦ hne (hp.eq_of_length hlen)

private lemma quasiparkSkel_covBy_unique_of_ne_bridge_one {X : Type*} [Preorder X] {n : ℕ}
    {x : Fin n → X} {b : Fin (n - 1) → X} {p₁ p₂ q : QuasiparkSkel x b}
    (h₁ : p₁ ⋖ q) (h₂ : p₂ ⋖ q) (hq : q.depth ≠ 1) : p₁ = p₂ := by
  cases q with
  | root _ =>
    exfalso
    cases p₁ with
    | root _ => exact h₁.1.2 h₁.1.1.symm
    | branch _ _ _ _ _ => exact h₁.1.1
    | bridge _ _ _ _ _ => exact h₁.1.1
  | branch i l hc hl hh =>
    have check_pred : ∀ p : QuasiparkSkel x b, p ⋖ .branch i l hc hl hh →
        (l.length = 2 ∧ p = .root i) ∨
          (3 ≤ l.length ∧ ∃ hc' hl' hh', p = .branch i l.dropLast hc' hl' hh') := by
      intro p hp
      have hplt := hp.1
      cases p with
      | root i' =>
        obtain rfl : i' = i := hplt.1
        by_cases hlen : l.length = 2
        · exact Or.inl ⟨hlen, rfl⟩
        · have hc' : l.dropLast.IsChain (· < ·) := hc.infix (List.dropLast_prefix l).isInfix
          have hl' : 2 ≤ l.dropLast.length := by simp; omega
          have hh' : l.dropLast.head? = some (toAntisymmetrization (· ≤ ·) (x i')) := by
            rw [← hh, List.head?_dropLast]; simp [show 1 < l.length by omega]
          let mid : QuasiparkSkel x b := .branch i' l.dropLast hc' hl' hh'
          have hm1 : QuasiparkSkel.root i' < mid := ⟨rfl, fun h ↦ h⟩
          have hm2 : mid < .branch i' l hc hl hh := ⟨⟨rfl, List.dropLast_prefix l⟩, fun h ↦ by
            have hlen2 := h.2.length_le; simp at hlen2; omega⟩
          exact False.elim (hp.2 hm1 hm2)
      | branch i' l' hc' hl' hh' =>
        have hi : i' = i := hplt.1.1
        have hpref : l' <+: l := hplt.1.2
        have hne : l' ≠ l := fun h ↦ hplt.2 ⟨hi.symm, h ▸ List.prefix_rfl⟩
        have hpref_dl : l' <+: l.dropLast := list_isPrefix_dropLast hpref hne
        have hlen_lt : l'.length < l.length :=
          Nat.lt_of_le_of_ne hpref.length_le fun h ↦ hne (hpref.eq_of_length h)
        have h3 : 3 ≤ l.length := by omega
        have hc_dl : l.dropLast.IsChain (· < ·) := hc.infix (List.dropLast_prefix l).isInfix
        have hl_dl : 2 ≤ l.dropLast.length := by simp; omega
        have hh_dl : l.dropLast.head? = some (toAntisymmetrization (· ≤ ·) (x i)) := by
          rw [← hh, List.head?_dropLast]; simp [show 1 < l.length by omega]
        by_cases heq_dl : l' = l.dropLast
        · subst hi heq_dl; exact Or.inr ⟨h3, hc_dl, hl_dl, hh_dl, rfl⟩
        · let mid : QuasiparkSkel x b := .branch i l.dropLast hc_dl hl_dl hh_dl
          have hm1 : QuasiparkSkel.branch i' l' hc' hl' hh' < mid :=
            ⟨⟨hi, hpref_dl⟩, fun h ↦ heq_dl
              (hpref_dl.eq_of_length (le_antisymm hpref_dl.length_le h.2.length_le))⟩
          have hm2 : mid < .branch i l hc hl hh := ⟨⟨rfl, List.dropLast_prefix l⟩, fun h ↦ by
            have hlen2 := h.2.length_le; simp at hlen2; omega⟩
          exact False.elim (hp.2 hm1 hm2)
      | bridge _ _ _ _ _ => exact False.elim hplt.1
    rcases check_pred p₁ h₁ with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      rcases check_pred p₂ h₂ with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      first | rfl | omega
  | bridge j l hc hl hh =>
    have h2 : 2 ≤ l.length := by simp only [QuasiparkSkel.depth] at hq; omega
    have check_pred : ∀ p : QuasiparkSkel x b, p ⋖ .bridge j l hc hl hh →
        ∃ hc' hl' hh', p = .bridge j l.dropLast hc' hl' hh' := by
      intro p hp
      have hplt := hp.1
      have hc_dl : l.dropLast.IsChain (· < ·) := hc.infix (List.dropLast_prefix l).isInfix
      have hl_dl : 1 ≤ l.dropLast.length := by simp; omega
      have hh_dl : l.dropLast.head? = some (toAntisymmetrization (· ≤ ·) (b j)) := by
        rw [← hh, List.head?_dropLast]; simp [show 1 < l.length by omega]
      cases p with
      | root i =>
        let mid : QuasiparkSkel x b := .bridge j l.dropLast hc_dl hl_dl hh_dl
        have hm1 : QuasiparkSkel.root i < mid := ⟨hplt.1, fun h ↦ h⟩
        have hm2 : mid < .bridge j l hc hl hh := ⟨⟨rfl, List.dropLast_prefix l⟩, fun h ↦ by
          have hlen2 := h.2.length_le; simp at hlen2; omega⟩
        exact False.elim (hp.2 hm1 hm2)
      | branch _ _ _ _ _ => exact False.elim hplt.1
      | bridge j' l' hc' hl' hh' =>
        have hj : j' = j := hplt.1.1
        have hpref : l' <+: l := hplt.1.2
        have hne : l' ≠ l := fun h ↦ hplt.2 ⟨hj.symm, h ▸ List.prefix_rfl⟩
        have hpref_dl : l' <+: l.dropLast := list_isPrefix_dropLast hpref hne
        by_cases heq_dl : l' = l.dropLast
        · subst hj heq_dl; exact ⟨hc_dl, hl_dl, hh_dl, rfl⟩
        · let mid : QuasiparkSkel x b := .bridge j l.dropLast hc_dl hl_dl hh_dl
          have hm1 : QuasiparkSkel.bridge j' l' hc' hl' hh' < mid :=
            ⟨⟨hj, hpref_dl⟩, fun h ↦ heq_dl
              (hpref_dl.eq_of_length (le_antisymm hpref_dl.length_le h.2.length_le))⟩
          have hm2 : mid < .bridge j l hc hl hh := ⟨⟨rfl, List.dropLast_prefix l⟩, fun h ↦ by
            have hlen2 := h.2.length_le; simp at hlen2; omega⟩
          exact False.elim (hp.2 hm1 hm2)
    obtain ⟨_, _, _, rfl⟩ := check_pred p₁ h₁
    obtain ⟨_, _, _, rfl⟩ := check_pred p₂ h₂
    rfl

private lemma fin_prev_succ {m : ℕ} (k : Fin m) :
    ((k.val + (m - 1)) % m + 1) % m = k.val := by
  have hklt : k.val < m := k.isLt
  by_cases hk : k.val = 0
  · have hmod : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hk, zero_add, hmod, show m - 1 + 1 = m by omega, Nat.mod_self]
  · have hsum : k.val + (m - 1) = m + (k.val - 1) := by omega
    have hmod : (k.val - 1) % m = k.val - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hsum, Nat.add_mod_left, hmod, show k.val - 1 + 1 = k.val by omega]
    exact Nat.mod_eq_of_lt hklt

private lemma fin_prev_ne_next {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    (⟨(k.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠
      ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  have hklt : k.val < m := k.isLt
  intro heq
  have hval := congrArg Fin.val heq
  dsimp at hval
  by_cases hk : k.val = 0
  · rw [hk, zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · have hsum : k.val + (m - 1) = m + (k.val - 1) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
    rcases lt_or_ge (k.val + 1) m with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hkm : k.val + 1 = m := by omega
      rw [hkm, Nat.mod_self] at hval; omega

private lemma quasiparkSkel_not_hasNontrivialLoop {X : Type*} [Preorder X] {n : ℕ}
    (x : Fin n → X) (b : Fin (n - 1) → X) :
    ¬ HasNontrivialLoop (QuasiparkSkel x b) := by
  rintro ⟨m, hm, c, hinj, hadj⟩
  have hsne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, -, hk₀⟩ := (Finset.univ : Finset (Fin m)).exists_max_image (fun k ↦ (c k).depth) hsne
  let kprev : Fin m := ⟨(k₀.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
  let knext : Fin m := ⟨(k₀.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hprev_adj : covAdj (c kprev) (c k₀) := by
    have h := hadj kprev
    rwa [show (⟨(kprev.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k₀ from
      Fin.ext (fin_prev_succ k₀)] at h
  have hnext_adj : covAdj (c knext) (c k₀) := covAdj_symm (hadj k₀)
  have hprev_cov : c kprev ⋖ c k₀ := hprev_adj.resolve_right fun h ↦ by
    have := quasiparkSkel_lt_depth_lt h.1; have := hk₀ kprev (Finset.mem_univ _); omega
  have hnext_cov : c knext ⋖ c k₀ := hnext_adj.resolve_right fun h ↦ by
    have := quasiparkSkel_lt_depth_lt h.1; have := hk₀ knext (Finset.mem_univ _); omega
  have hc_ne : c kprev ≠ c knext := fun h ↦ fin_prev_ne_next hm k₀ (hinj h)
  have hdepth_one : (c k₀).depth = 1 := by
    by_contra hne1
    exact hc_ne (quasiparkSkel_covBy_unique_of_ne_bridge_one hprev_cov hnext_cov hne1)
  have hdepth_le : ∀ k : Fin m, (c k).depth ≤ 1 := fun k ↦
    (hk₀ k (Finset.mem_univ _)).trans hdepth_one.le
  obtain ⟨k₁, -, hk₁⟩ := (Finset.univ : Finset (Fin m)).exists_max_image (fun k ↦ (c k).spine) hsne
  let k₁prev : Fin m := ⟨(k₁.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
  let k₁next : Fin m := ⟨(k₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hadj_spine : ∀ p q : QuasiparkSkel x b, p.depth ≤ 1 → q.depth ≤ 1 → covAdj p q →
      p.spine = q.spine + 1 ∨ q.spine = p.spine + 1 := by
    intro p q hp hq hcov
    have hlt_spine : ∀ u v : QuasiparkSkel x b, u.depth ≤ 1 → v.depth ≤ 1 → u < v →
        u.spine = v.spine + 1 ∨ v.spine = u.spine + 1 := by
      intro u v hu hv huv
      cases u with
      | root i =>
        cases v with
        | root _ => exact False.elim (huv.2 huv.1.symm)
        | branch _ _ _ _ _ => simp only [QuasiparkSkel.depth] at hv; omega
        | bridge j _ _ _ _ => simp only [QuasiparkSkel.spine]; rcases huv.1 with h | h <;> omega
      | branch _ _ _ _ _ => simp only [QuasiparkSkel.depth] at hu; omega
      | bridge _ _ _ _ _ =>
        cases v with
        | root _ => exact False.elim huv.1
        | branch _ _ _ _ _ => exact False.elim huv.1
        | bridge _ _ _ _ _ =>
          have hdp := quasiparkSkel_lt_depth_lt huv
          simp only [QuasiparkSkel.depth] at hu hv hdp; omega
    rcases hcov with h1 | h2
    · exact hlt_spine p q hp hq h1.1
    · exact (hlt_spine q p hq hp h2.1).symm
  have hspine_inj : ∀ p q : QuasiparkSkel x b,
      p.depth ≤ 1 → q.depth ≤ 1 → p.spine = q.spine → p = q := by
    intro p q hp hq hsp
    cases p with
    | root i =>
      cases q with
      | root i' => simp only [QuasiparkSkel.spine] at hsp; rw [Fin.ext (by omega : i.val = i'.val)]
      | branch _ _ _ _ _ => simp only [QuasiparkSkel.depth] at hq; omega
      | bridge _ _ _ _ _ => simp only [QuasiparkSkel.spine] at hsp; omega
    | branch _ _ _ _ _ => simp only [QuasiparkSkel.depth] at hp; omega
    | bridge j l₁ _ hl₁ hh₁ =>
      cases q with
      | root _ => simp only [QuasiparkSkel.spine] at hsp; omega
      | branch _ _ _ _ _ => simp only [QuasiparkSkel.depth] at hq; omega
      | bridge j' l₂ _ hl₂ hh₂ =>
        simp only [QuasiparkSkel.depth, QuasiparkSkel.spine] at hp hq hsp
        obtain rfl : j = j' := Fin.ext (by omega)
        cases l₁ with
        | nil => simp at hl₁
        | cons a t₁ =>
          cases t₁ with
          | cons _ _ => simp at hp
          | nil =>
            cases l₂ with
            | nil => simp at hl₂
            | cons a' t₂ =>
              cases t₂ with
              | cons _ _ => simp at hq
              | nil =>
                simp only [List.head?_cons, Option.some.injEq] at hh₁ hh₂
                subst hh₁ hh₂; rfl
  have hprev_adj₁ : covAdj (c k₁prev) (c k₁) := by
    have h := hadj k₁prev
    rwa [show (⟨(k₁prev.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k₁ from
      Fin.ext (fin_prev_succ k₁)] at h
  have hnext_adj₁ : covAdj (c k₁next) (c k₁) := covAdj_symm (hadj k₁)
  have hsp_prev : (c k₁prev).spine + 1 = (c k₁).spine := by
    rcases hadj_spine _ _ (hdepth_le k₁prev) (hdepth_le k₁) hprev_adj₁ with h | h
    · exfalso; have := hk₁ k₁prev (Finset.mem_univ _); omega
    · exact h.symm
  have hsp_next : (c k₁next).spine + 1 = (c k₁).spine := by
    rcases hadj_spine _ _ (hdepth_le k₁next) (hdepth_le k₁) hnext_adj₁ with h | h
    · exfalso; have := hk₁ k₁next (Finset.mem_univ _); omega
    · exact h.symm
  have hck_eq : c k₁prev = c k₁next :=
    hspine_inj _ _ (hdepth_le k₁prev) (hdepth_le k₁next) (by omega)
  exact fin_prev_ne_next hm k₁ (hinj hck_eq)

private structure QuasiparkBlowup {X : Type*} [Preorder X] {n : ℕ}
    (x : Fin n → X) (b : Fin (n - 1) → X) where
  q : QuasiparkSkel x b
  val : X
  prop : toAntisymmetrization (· ≤ ·) val = QuasiparkSkel.target q

private instance QuasiparkBlowup.instPreorder {X : Type*} [Preorder X] {n : ℕ}
    {x : Fin n → X} {b : Fin (n - 1) → X} : Preorder (QuasiparkBlowup x b) where
  le w₁ w₂ := w₁.q ≤ w₂.q
  le_refl w := le_rfl
  le_trans _ _ _ := le_trans

/-- Every finite nonempty connected preorder is a p-morphic image of a quasipark (Shehtman,
1999). -/
theorem exists_quasipark_pMorphism.{u} {X : Type u} [Preorder X] [Finite X] [Nonempty X]
    (hconn : ∀ x y : X, Relation.ReflTransGen (fun u v ↦ u ≤ v ∨ v ≤ u) x y) :
    ∃ (W : Type u) (inst : Preorder W) (f : W → X),
      @IsQuasipark W inst ∧
        Function.Surjective f ∧
        (∀ x y : W, @LE.le W inst.toLE x y → f x ≤ f y) ∧
        (∀ (x : W) (y' : X), f x ≤ y' → ∃ y : W, @LE.le W inst.toLE x y ∧ f y = y') := by
  classical
  have hfin_anti : Finite (Antisymmetrization X (· ≤ ·)) := finite_antisymmetrization
  obtain ⟨n, hn, x, hx_surj, hx_chain⟩ := exists_surjective_walk hconn
  let b : Fin (n - 1) → X := fun j ↦
    if x ⟨j.val, by omega⟩ ≤ x ⟨j.val + 1, by omega⟩
    then x ⟨j.val + 1, by omega⟩ else x ⟨j.val, by omega⟩
  have hb_left : ∀ j : Fin (n - 1), x ⟨j.val, by omega⟩ ≤ b j := fun j ↦ by
    dsimp [b]; split_ifs with h <;> [exact h; exact le_rfl]
  have hb_right : ∀ j : Fin (n - 1), x ⟨j.val + 1, by omega⟩ ≤ b j := fun j ↦ by
    dsimp [b]; split_ifs with h <;> [exact le_rfl; exact (hx_chain j).resolve_left h]
  have hP_fin : Finite (QuasiparkSkel x b) := by
    have : Fintype (Antisymmetrization X (· ≤ ·)) := Fintype.ofFinite _
    let emb : QuasiparkSkel x b → Fin n ⊕
        (Fin n × {l : List (Antisymmetrization X (· ≤ ·)) // l.Nodup}) ⊕
        (Fin (n - 1) × {l : List (Antisymmetrization X (· ≤ ·)) // l.Nodup}) := fun q ↦
      match q with
      | .root i => Sum.inl i
      | .branch i l hc _ _ => Sum.inr (Sum.inl (i, ⟨l, list_isChain_lt_nodup hc⟩))
      | .bridge j l hc _ _ => Sum.inr (Sum.inr (j, ⟨l, list_isChain_lt_nodup hc⟩))
    refine Finite.of_injective emb fun q₁ q₂ hq ↦ ?_
    cases q₁ <;> cases q₂ <;> simp only [emb, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      Subtype.mk.injEq] at hq
    all_goals first | contradiction | (subst hq; rfl) | (rcases hq with ⟨rfl, rfl⟩; rfl)
  let W := QuasiparkBlowup x b
  let f : W → X := fun w ↦ w.val
  have hW_fin : Finite W := by
    refine Finite.of_injective (fun w : W ↦ (w.q, w.val)) fun w₁ w₂ h ↦ ?_
    rcases w₁ with ⟨q₁, v₁, p₁⟩; rcases w₂ with ⟨q₂, v₂, p₂⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  let φ : Antisymmetrization W (· ≤ ·) ≃o QuasiparkSkel x b :=
    { toFun := Quotient.lift (fun w : W ↦ w.q) fun _ _ ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂
      invFun := fun q ↦ toAntisymmetrization (· ≤ ·)
        ⟨q, ofAntisymmetrization (· ≤ ·) (QuasiparkSkel.target q),
          toAntisymmetrization_ofAntisymmetrization (· ≤ ·) _⟩
      left_inv := fun q₀ ↦ by
        induction q₀ using Antisymmetrization.induction_on with | _ w
        exact Quotient.sound ⟨show w.q ≤ w.q from le_rfl, show w.q ≤ w.q from le_rfl⟩
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        induction a using Antisymmetrization.induction_on with | _ w₁
        induction b using Antisymmetrization.induction_on with | _ w₂
        exact (toAntisymmetrization_le_toAntisymmetrization_iff (α := W)).symm }
  have hW_loop : ¬ HasNontrivialLoop (Antisymmetrization W (· ≤ ·)) := by
    rw [hasNontrivialLoop_iff_of_orderIso φ]
    exact quasiparkSkel_not_hasNontrivialLoop x b
  have hP_min : Set.range (QuasiparkSkel.root (x := x) (b := b)) =
      {q : QuasiparkSkel x b | IsMin q} := by
    ext q
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩ p hp
      cases p with
      | root i' => obtain rfl : i' = i := hp; exact le_rfl
      | branch _ _ _ _ _ => exact False.elim hp
      | bridge _ _ _ _ _ => exact False.elim hp
    · intro hq
      cases q with
      | root i => exact ⟨i, rfl⟩
      | branch i l hc hl hh => exact False.elim (hq (show QuasiparkSkel.root i ≤ _ from rfl))
      | bridge j l hc hl hh =>
        exact False.elim (hq (show QuasiparkSkel.root ⟨j.val, by omega⟩ ≤ _ from Or.inl rfl))
  have hP_inter : ∀ i j : Fin n,
      (Set.Ici (QuasiparkSkel.root (x := x) (b := b) i) ∩
        Set.Ici (QuasiparkSkel.root (x := x) (b := b) j)).Nonempty ↔
        Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 1 := by
    intro i j
    constructor
    · rintro ⟨q, hqi, hqj⟩
      cases q with
      | root k => obtain rfl : i = k := hqi; obtain rfl : j = i := hqj; simp
      | branch k _ _ _ _ => obtain rfl : i = k := hqi; obtain rfl : j = i := hqj; simp
      | bridge k _ _ _ _ =>
        have hi : i.val = k.val ∨ i.val = k.val + 1 := hqi
        have hj : j.val = k.val ∨ j.val = k.val + 1 := hqj
        omega
    · intro hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have hj1 : j.val = i.val + 1 := by omega
        let k : Fin (n - 1) := ⟨i.val, by omega⟩
        exact ⟨.bridge k [toAntisymmetrization (· ≤ ·) (b k)] (.singleton _) le_rfl rfl,
          Or.inl rfl, Or.inr hj1⟩
      · exact ⟨.root i, Set.mem_Ici.mpr le_rfl, Fin.ext heq ▸ Set.mem_Ici.mpr le_rfl⟩
      · have hi1 : i.val = j.val + 1 := by omega
        let k : Fin (n - 1) := ⟨j.val, by omega⟩
        exact ⟨.bridge k [toAntisymmetrization (· ≤ ·) (b k)] (.singleton _) le_rfl rfl,
          Or.inr hi1, Or.inl rfl⟩
  have hW_park : IsQuasipark W := by
    refine ⟨hW_fin, hW_loop, n, φ.symm ∘ QuasiparkSkel.root,
      φ.symm.injective.comp fun _ _ h ↦ QuasiparkSkel.root.inj h, ?_, fun i j ↦ ?_⟩
    · ext q
      simp only [Set.mem_range, Function.comp_apply, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, rfl⟩ y hy
        have hmin : IsMin (QuasiparkSkel.root (x := x) (b := b) i) := by
          rw [← Set.mem_ofPred_eq (p := IsMin), ← hP_min]
          exact ⟨i, rfl⟩
        simpa only [OrderIso.symm_apply_apply] using φ.symm.monotone (hmin (φ.monotone hy))
      · intro hq
        have hminP : IsMin (φ q) := fun p hp ↦
          φ.le_symm_apply.mp (hq (φ.symm_apply_le.mpr hp))
        have hmem : φ q ∈ {p : QuasiparkSkel x b | IsMin p} := hminP
        rw [← hP_min] at hmem
        obtain ⟨i, hi⟩ := hmem
        exact ⟨i, by rw [hi, OrderIso.symm_apply_apply]⟩
    · rw [← hP_inter i j]
      exact ⟨fun ⟨z, hzi, hzj⟩ ↦ ⟨φ z, Set.mem_Ici.mpr (φ.symm_apply_le.mp hzi),
          Set.mem_Ici.mpr (φ.symm_apply_le.mp hzj)⟩,
        fun ⟨z, hzi, hzj⟩ ↦ ⟨φ.symm z, φ.symm.monotone hzi, φ.symm.monotone hzj⟩⟩
  have htarget_mono : ∀ {q₁ q₂ : QuasiparkSkel x b}, q₁ ≤ q₂ →
      QuasiparkSkel.target q₁ ≤ QuasiparkSkel.target q₂ := by
    intro q₁ q₂ hle
    cases q₁ with
    | root i =>
      cases q₂ with
      | root i' => obtain rfl : i = i' := hle; exact le_rfl
      | branch i' l hc hl hh =>
        obtain rfl : i = i' := hle
        have hhead : l.head (List.ne_nil_of_length_pos (by omega)) =
            toAntisymmetrization (· ≤ ·) (x i) := by
          rw [← Option.some_inj, ← List.head?_eq_some_head, hh]
        simpa [QuasiparkSkel.target, ← hhead] using
          list_isChain_lt_head_le_getLast hc (List.ne_nil_of_length_pos (by omega))
      | bridge j l hc hl hh =>
        have hhead : l.head (List.ne_nil_of_length_pos (by omega)) =
            toAntisymmetrization (· ≤ ·) (b j) := by
          rw [← Option.some_inj, ← List.head?_eq_some_head, hh]
        have hxb_le : toAntisymmetrization (· ≤ ·) (x i) ≤
            toAntisymmetrization (· ≤ ·) (b j) := by
          rcases hle with h1 | h2
          · rw [show i = ⟨j.val, by omega⟩ from Fin.ext h1]
            exact toAntisymmetrization_mono (hb_left j)
          · rw [show i = ⟨j.val + 1, by omega⟩ from Fin.ext h2]
            exact toAntisymmetrization_mono (hb_right j)
        exact hxb_le.trans (by simpa [QuasiparkSkel.target, ← hhead] using
          list_isChain_lt_head_le_getLast hc (List.ne_nil_of_length_pos (by omega)))
    | branch _ _ _ _ _ =>
      cases q₂ with
      | root _ => exact False.elim hle
      | branch _ _ hc₂ _ _ =>
        rcases hle with ⟨rfl, hp⟩
        exact list_isChain_lt_getLast_le_of_prefix hc₂ hp _ _
      | bridge _ _ _ _ _ => exact False.elim hle
    | bridge _ _ _ _ _ =>
      cases q₂ with
      | root _ => exact False.elim hle
      | branch _ _ _ _ _ => exact False.elim hle
      | bridge _ _ hc₂ _ _ =>
        rcases hle with ⟨rfl, hp⟩
        exact list_isChain_lt_getLast_le_of_prefix hc₂ hp _ _
  refine ⟨W, inferInstance, f, hW_park, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨i, rfl⟩ := hx_surj y
    exact ⟨⟨.root i, x i, rfl⟩, rfl⟩
  · intro w₁ w₂ hle
    have ht := htarget_mono hle
    rw [← w₁.prop, ← w₂.prop] at ht
    exact toAntisymmetrization_le_toAntisymmetrization_iff.mp ht
  · intro w y' hy'
    let q' := toAntisymmetrization (· ≤ ·) y'
    have ht_le : QuasiparkSkel.target w.q ≤ q' := by
      rw [← w.prop]; exact toAntisymmetrization_mono hy'
    rcases eq_or_lt_of_le ht_le with heq | hlt
    · exact ⟨⟨w.q, y', heq.symm⟩, show w.q ≤ w.q from le_rfl, rfl⟩
    · rcases w with ⟨q, y, hy⟩
      cases q with
      | root i =>
        let l' := [toAntisymmetrization (· ≤ ·) (x i), q']
        exact ⟨⟨.branch i l' (List.isChain_pair.mpr hlt) (by simp [l']) rfl, y',
          by simp [QuasiparkSkel.target, l', q']⟩, rfl, rfl⟩
      | branch i l hc hl hh =>
        let l' := l ++ [q']
        have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hc' : l'.IsChain (· < ·) := hc.append (.singleton q') fun u hu v hv ↦ by
          rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hu
          rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
          subst hu hv; exact hlt
        have hh' : l'.head? = some (toAntisymmetrization (· ≤ ·) (x i)) := by
          cases l with
          | nil => exact absurd rfl hne
          | cons a t => simpa [l'] using hh
        exact ⟨⟨.branch i l' hc' (by simp [l']; omega) hh', y',
          by simp [QuasiparkSkel.target, l', q']⟩, ⟨rfl, List.prefix_append l [q']⟩, rfl⟩
      | bridge j l hc hl hh =>
        let l' := l ++ [q']
        have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hc' : l'.IsChain (· < ·) := hc.append (.singleton q') fun u hu v hv ↦ by
          rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hu
          rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
          subst hu hv; exact hlt
        have hh' : l'.head? = some (toAntisymmetrization (· ≤ ·) (b j)) := by
          cases l with
          | nil => exact absurd rfl hne
          | cons a t => simpa [l'] using hh
        exact ⟨⟨.bridge j l' hc' (by simp [l']) hh', y',
          by simp [QuasiparkSkel.target, l', q']⟩, ⟨rfl, List.prefix_append l [q']⟩, rfl⟩

end ShehtmanPreimage

/-! ### Quasipark decomposition helper -/

section QuasiparkDecomposition

/-- Decomposition of a nonempty quasipark `W` into finitely many quasitrees `Set.Ici (r i)`
generated by minimal cluster representatives `r : Fin n → W` (`0 < n`) and shared bridge
quasitrees `Set.Ici (d k)` for `k : Fin (n - 1)`, with `d k` strictly above `r k` and `r (k + 1)`.
-/
theorem IsQuasipark.decomposition {W : Type*} [Preorder W] [Nonempty W] (hQ : IsQuasipark W) :
    ∃ (n : ℕ) (_ : 0 < n) (r : Fin n → W) (d : Fin (n - 1) → W),
      (∀ x : W, ∃ i : Fin n, x ∈ Set.Ici (r i)) ∧
      (∀ i : Fin n, IsQuasitree {x : W // x ∈ Set.Ici (r i)}) ∧
      (∀ i j : Fin n,
        (Set.Ici (r i) ∩ Set.Ici (r j)).Nonempty ↔
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 1) ∧
      (∀ k : Fin (n - 1),
        Set.Ici (r ⟨k.val, by omega⟩) ∩ Set.Ici (r ⟨k.val + 1, by omega⟩) = Set.Ici (d k)) ∧
      (∀ k : Fin (n - 1), IsQuasitree {x : W // d k ≤ x}) ∧
      (∀ k : Fin (n - 1),
        r ⟨k.val, by omega⟩ < d k ∧ r ⟨k.val + 1, by omega⟩ < d k) := by
  classical
  have hfin : Finite W := hQ.1
  have hfin_anti : Finite (Antisymmetrization W (· ≤ ·)) := finite_antisymmetrization
  obtain ⟨n, c, hc_inj, hc_range, hc_inter⟩ := hQ.2.2
  have hn : 0 < n := by
    let w₀ : W := Classical.arbitrary W
    obtain ⟨m, _, hm⟩ :=
      (Set.toFinite (Set.univ : Set (Antisymmetrization W (· ≤ ·)))).exists_minimal
        ⟨toAntisymmetrization (· ≤ ·) w₀, Set.mem_univ _⟩
    have hm_min : IsMin m := fun y hy ↦ hm (Set.mem_univ _) hy
    have hmem : m ∈ {q : Antisymmetrization W (· ≤ ·) | IsMin q} := hm_min
    rw [← hc_range] at hmem
    obtain ⟨i, _⟩ := hmem
    exact i.pos
  let r : Fin n → W := fun i ↦ ofAntisymmetrization (· ≤ ·) (c i)
  have hr_anti : ∀ i : Fin n, toAntisymmetrization (· ≤ ·) (r i) = c i := fun i ↦
    toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (c i)
  have hinter : ∀ i j : Fin n,
      (Set.Ici (r i) ∩ Set.Ici (r j)).Nonempty ↔
        Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 1 := by
    intro i j
    rw [← hc_inter i j]
    constructor
    · rintro ⟨w, hwi, hwj⟩
      refine ⟨toAntisymmetrization _ w, ?_, ?_⟩
      · simpa only [Set.mem_Ici, ← hr_anti i] using toAntisymmetrization_mono hwi
      · simpa only [Set.mem_Ici, ← hr_anti j] using toAntisymmetrization_mono hwj
    · rintro ⟨q, hqi, hqj⟩
      induction q using Antisymmetrization.induction_on with | _ w
      refine ⟨w, ?_, ?_⟩
      · rw [Set.mem_Ici, ← toAntisymmetrization_le_toAntisymmetrization_iff, hr_anti i]
        exact hqi
      · rw [Set.mem_Ici, ← toAntisymmetrization_le_toAntisymmetrization_iff, hr_anti j]
        exact hqj
  have hd_spec : ∀ k : Fin (n - 1),
      ∃ d_k ∈ Set.Ici (r ⟨k.val, by omega⟩) ∩ Set.Ici (r ⟨k.val + 1, by omega⟩),
        Set.Ici (r ⟨k.val, by omega⟩) ∩ Set.Ici (r ⟨k.val + 1, by omega⟩) = Set.Ici d_k := by
    intro k
    have hne : (Set.Ici (r ⟨k.val, by omega⟩) ∩ Set.Ici (r ⟨k.val + 1, by omega⟩)).Nonempty :=
      (hinter ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩).mpr (by dsimp; omega)
    exact hQ.exists_least_inter_ici hne
  let d : Fin (n - 1) → W := fun k ↦ (hd_spec k).choose
  refine ⟨n, hn, r, d, ?_, ?_, hinter, ?_, ?_, ?_⟩
  · intro x
    let S := Set.Iic (toAntisymmetrization (· ≤ ·) x)
    obtain ⟨m, hm, hmmin⟩ :=
      (Set.toFinite S).exists_minimal ⟨toAntisymmetrization (· ≤ ·) x, le_rfl⟩
    have hm_min : IsMin m := fun y hy ↦ hmmin (hy.trans hm) hy
    have hmem : m ∈ {q : Antisymmetrization W (· ≤ ·) | IsMin q} := hm_min
    rw [← hc_range] at hmem
    obtain ⟨i, hi⟩ := hmem
    refine ⟨i, ?_⟩
    rw [Set.mem_Ici, ← toAntisymmetrization_le_toAntisymmetrization_iff, hr_anti i, hi]
    exact hm
  · intro i
    exact hQ.isQuasitree_ici (r i)
  · intro k
    exact (hd_spec k).choose_spec.2
  · intro k
    exact hQ.isQuasitree_ici (d k)
  · intro k
    have hmem := (hd_spec k).choose_spec.1
    change r ⟨k.val, by omega⟩ ≤ d k ∧ r ⟨k.val + 1, by omega⟩ ≤ d k at hmem
    refine ⟨lt_of_le_not_ge hmem.1 fun hle ↦ ?_, lt_of_le_not_ge hmem.2 fun hle ↦ ?_⟩
    · have hc1 : c ⟨k.val, by omega⟩ ∈ {q : Antisymmetrization W (· ≤ ·) | IsMin q} := by
        rw [← hc_range]; exact ⟨_, rfl⟩
      have hle' : c ⟨k.val + 1, by omega⟩ ≤ c ⟨k.val, by omega⟩ := by
        rw [← hr_anti, ← hr_anti]
        exact toAntisymmetrization_mono (hmem.2.trans hle)
      have hval := congrArg Fin.val (hc_inj (le_antisymm (hc1 hle') hle'))
      dsimp at hval; omega
    · have hc2 : c ⟨k.val + 1, by omega⟩ ∈ {q : Antisymmetrization W (· ≤ ·) | IsMin q} := by
        rw [← hc_range]; exact ⟨_, rfl⟩
      have hle' : c ⟨k.val, by omega⟩ ≤ c ⟨k.val + 1, by omega⟩ := by
        rw [← hr_anti, ← hr_anti]
        exact toAntisymmetrization_mono (hmem.1.trans hle)
      have hval := congrArg Fin.val (hc_inj (le_antisymm hle' (hc2 hle')))
      dsimp at hval; omega

end QuasiparkDecomposition

end MetricModalLogic
