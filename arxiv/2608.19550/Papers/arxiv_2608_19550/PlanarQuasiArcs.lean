module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Kneser
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2608_19550.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Balanced Quasi-Arcs in the Projective Plane
Classification and extremal characterization of balanced quasi-arcs in $\mathrm{PG}(2, q)$
under standard Lean axioms.
## Main declarations
* `Papers.arxiv_2608_19550.planarSidePoint12`, `planarSidePoint23`, `planarSidePoint13`,
  `planarSideSet`, `planarQuasiArcSet`: triangle-side parametrizations, collinearity ($c = ab$),
  and reductions (`isWeakArc_planarSideSet_iff`, `exists_isBalancedQuasiArc_pg_two_iff`,
  `exists_isBalancedQuasiArc_pg_two_iff_mul_card`).
* `Papers.arxiv_2608_19550.le_half_card_sub_one_of_isBalancedQuasiArc_pg_two`,
  `kneser_mul_planar_bound`: universal bound and Kneser specialization.
* `Papers.arxiv_2608_19550.unitSquares`, `unitNonsquares`,
  `eq_planarQuasiArcSet_of_isBalancedQuasiArc_half`,
  `exists_linearEquiv_image_eq_of_isBalancedQuasiArc_half`: odd-$q$ classification.
* `Papers.arxiv_2608_19550.cyclicMinProdBound`, `min_card_mul_eq_cyclicMinProdBound`:
  minimum product set size in finite cyclic groups.
* `Papers.arxiv_2608_19550.admissibleDivCosetPairs`, `planarMaxQuasiArcParam`,
  `le_planarMaxQuasiArcParam_of_isBalancedQuasiArc`, `isBalancedQuasiArc_coset_construction`,
  `exists_isBalancedQuasiArc_planarMaxQuasiArcParam`, `planarMaxQuasiArcParam_of_odd`,
  `planarMaxQuasiArcParam_sixteen`: maximum parameter, construction, odd-$q$ corollary, $q=16$.
## Source correspondence
Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`),
Section 2.2: ,  + Remark,
, , , , Odd-$q$
Corollary, $q = 16$ Remark.
-/

public section

namespace Papers.arxiv_2608_19550

open scoped Finset Pointwise

/-! ### 1. Triangle Side Parametrization and Collinearity Reduction -/
section PlanarSides
theorem vec12_ne_zero {F : Type*} [Field F] (a : Fˣ) : (![1, -(a : F), 0] : Fin 3 → F) ≠ 0 :=
  fun h ↦ one_ne_zero (α := F) (by simpa using congrFun h 0)
theorem vec23_ne_zero {F : Type*} [Field F] (b : Fˣ) : (![0, 1, (b : F)] : Fin 3 → F) ≠ 0 :=
  fun h ↦ one_ne_zero (α := F) (by simpa using congrFun h 1)
theorem vec13_ne_zero {F : Type*} [Field F] (c : Fˣ) : (![1, 0, (c : F)] : Fin 3 → F) ≠ 0 :=
  fun h ↦ one_ne_zero (α := F) (by simpa using congrFun h 0)

/-- Parametrization $P_1(a) = [1 : -a : 0]$ of `edgeInterior (fundamentalPoint 2 F) 0 1`. -/
@[expose] def planarSidePoint12 {F : Type*} [Field F] (a : Fˣ) : PG 2 F :=
  Projectivization.mk F ![1, -(a : F), 0] (vec12_ne_zero a)
theorem planarSidePoint12_def {F : Type*} [Field F] (a : Fˣ) :
    planarSidePoint12 a = Projectivization.mk F ![1, -(a : F), 0] (vec12_ne_zero a) := rfl
/-- Parametrization $P_2(b) = [0 : 1 : b]$ of `edgeInterior (fundamentalPoint 2 F) 1 2`. -/
@[expose] def planarSidePoint23 {F : Type*} [Field F] (b : Fˣ) : PG 2 F :=
  Projectivization.mk F ![0, 1, (b : F)] (vec23_ne_zero b)
theorem planarSidePoint23_def {F : Type*} [Field F] (b : Fˣ) :
    planarSidePoint23 b = Projectivization.mk F ![0, 1, (b : F)] (vec23_ne_zero b) := rfl
/-- Parametrization $P_3(c) = [1 : 0 : c]$ of `edgeInterior (fundamentalPoint 2 F) 0 2`. -/
@[expose] def planarSidePoint13 {F : Type*} [Field F] (c : Fˣ) : PG 2 F :=
  Projectivization.mk F ![1, 0, (c : F)] (vec13_ne_zero c)
theorem planarSidePoint13_def {F : Type*} [Field F] (c : Fˣ) :
    planarSidePoint13 c = Projectivization.mk F ![1, 0, (c : F)] (vec13_ne_zero c) := rfl
private lemma injective_planarSide_aux {F : Type*} [Field F] {f : Fˣ → Fin 3 → F}
    (hf : ∀ a, f a ≠ 0) (k₀ k₁ : Fin 3) (h0 : ∀ a, f a k₀ = 1)
    (h1 : Function.Injective (fun a ↦ f a k₁)) :
    Function.Injective (fun a ↦ Projectivization.mk F (f a) (hf a)) := fun a b h ↦ by
  rw [Projectivization.mk_eq_mk_iff'] at h; obtain ⟨t, ht⟩ := h
  exact h1 (by simpa [(by simpa [h0] using congrFun ht k₀ : t = 1)] using (congrFun ht k₁).symm)
theorem injective_planarSidePoint12 {F : Type*} [Field F] :
    Function.Injective (planarSidePoint12 (F := F)) := injective_planarSide_aux vec12_ne_zero 0 1
  (fun _ ↦ rfl) fun _ _ h ↦ Units.ext (neg_inj.mp (by simpa using h))
@[simp, grind =] theorem planarSidePoint12_inj {F : Type*} [Field F] {a₁ a₂ : Fˣ} :
    planarSidePoint12 a₁ = planarSidePoint12 a₂ ↔ a₁ = a₂ := injective_planarSidePoint12.eq_iff
theorem injective_planarSidePoint23 {F : Type*} [Field F] :
    Function.Injective (planarSidePoint23 (F := F)) := injective_planarSide_aux vec23_ne_zero 1 2
  (fun _ ↦ rfl) fun _ _ h ↦ Units.ext (by simpa using h)
@[simp, grind =] theorem planarSidePoint23_inj {F : Type*} [Field F] {b₁ b₂ : Fˣ} :
    planarSidePoint23 b₁ = planarSidePoint23 b₂ ↔ b₁ = b₂ := injective_planarSidePoint23.eq_iff
theorem injective_planarSidePoint13 {F : Type*} [Field F] :
    Function.Injective (planarSidePoint13 (F := F)) := injective_planarSide_aux vec13_ne_zero 0 2
  (fun _ ↦ rfl) fun _ _ h ↦ Units.ext (by simpa using h)
@[simp, grind =] theorem planarSidePoint13_inj {F : Type*} [Field F] {c₁ c₂ : Fˣ} :
    planarSidePoint13 c₁ = planarSidePoint13 c₂ ↔ c₁ = c₂ := injective_planarSidePoint13.eq_iff
@[simp] theorem pointSupport_planarSidePoint12 {F : Type*} [Field F] (a : Fˣ) :
    pointSupport (planarSidePoint12 a) = {0, 1} := by
  ext i; rw [planarSidePoint12_def, mem_pointSupport_mk_iff]; fin_cases i <;> simp [a.ne_zero]
@[simp] theorem pointSupport_planarSidePoint23 {F : Type*} [Field F] (b : Fˣ) :
    pointSupport (planarSidePoint23 b) = {1, 2} := by
  ext i; rw [planarSidePoint23_def, mem_pointSupport_mk_iff]; fin_cases i <;> simp [b.ne_zero]
@[simp] theorem pointSupport_planarSidePoint13 {F : Type*} [Field F] (c : Fˣ) :
    pointSupport (planarSidePoint13 c) = {0, 2} := by
  ext i; rw [planarSidePoint13_def, mem_pointSupport_mk_iff]; fin_cases i <;> simp [c.ne_zero]
private lemma mem_edgeInterior_of_rep {F : Type*} [Field F] {i j : Fin 3} {v : Fin 3 → F}
    (hv : v ≠ 0) (hv_eq : v = v i • Pi.single i 1 + v j • Pi.single j 1)
    (hsupp : pointSupport (Projectivization.mk F v hv) = {i, j}) (hij : i ≠ j) :
    Projectivization.mk F v hv ∈ edgeInterior (fundamentalPoint 2 F) i j := by
  rw [mem_edgeInterior_iff]; refine ⟨?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Projectivization.Subspace.mem_submodule_iff _ hv, hv_eq,
      Projectivization.submodule_joinLine, fundamentalPoint_def, fundamentalPoint_def,
      Projectivization.submodule_mk, Projectivization.submodule_mk]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · have hm := congrArg (j ∈ pointSupport ·) h
    rw [hsupp, pointSupport_fundamentalPoint] at hm; simp [hij.symm] at hm
  · have hm := congrArg (i ∈ pointSupport ·) h
    rw [hsupp, pointSupport_fundamentalPoint] at hm; simp [hij] at hm
theorem planarSidePoint12_mem_edgeInterior {F : Type*} [Field F] (a : Fˣ) :
    planarSidePoint12 a ∈ edgeInterior (fundamentalPoint 2 F) 0 1 :=
  mem_edgeInterior_of_rep (vec12_ne_zero a) (by ext k; fin_cases k <;> simp)
    (by simpa [planarSidePoint12_def] using pointSupport_planarSidePoint12 a) (by decide)
theorem planarSidePoint23_mem_edgeInterior {F : Type*} [Field F] (b : Fˣ) :
    planarSidePoint23 b ∈ edgeInterior (fundamentalPoint 2 F) 1 2 :=
  mem_edgeInterior_of_rep (vec23_ne_zero b) (by ext k; fin_cases k <;> simp)
    (by simpa [planarSidePoint23_def] using pointSupport_planarSidePoint23 b) (by decide)
theorem planarSidePoint13_mem_edgeInterior {F : Type*} [Field F] (c : Fˣ) :
    planarSidePoint13 c ∈ edgeInterior (fundamentalPoint 2 F) 0 2 :=
  mem_edgeInterior_of_rep (vec13_ne_zero c) (by ext k; fin_cases k <;> simp)
    (by simpa [planarSidePoint13_def] using pointSupport_planarSidePoint13 c) (by decide)
theorem planarSidePoint12_ne_planarSidePoint23 {F : Type*} [Field F] (a b : Fˣ) :
    planarSidePoint12 a ≠ planarSidePoint23 b :=
  fun h ↦ by simpa using congrArg (0 ∈ pointSupport ·) h
theorem planarSidePoint12_ne_planarSidePoint13 {F : Type*} [Field F] (a c : Fˣ) :
    planarSidePoint12 a ≠ planarSidePoint13 c :=
  fun h ↦ by simpa using congrArg (1 ∈ pointSupport ·) h
theorem planarSidePoint23_ne_planarSidePoint13 {F : Type*} [Field F] (b c : Fˣ) :
    planarSidePoint23 b ≠ planarSidePoint13 c :=
  fun h ↦ by simpa using congrArg (1 ∈ pointSupport ·) h
private lemma rep_decomp_of_mem_edgeInterior {F : Type*} [Field F] {i j : Fin 3}
    {x : PG 2 F} (hx : x ∈ edgeInterior (fundamentalPoint 2 F) i j) :
    ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧
      x.rep = α • (Pi.single i (1 : F) : Fin 3 → F) + β • Pi.single j 1 := by
  rcases mem_edgeInterior_iff.mp hx with ⟨_, hxi, hxj⟩
  have hmem : x.rep ∈ (fundamentalPoint 2 F i).submodule ⊔ (fundamentalPoint 2 F j).submodule := by
    rw [← Projectivization.submodule_joinLine]
    exact (Projectivization.Subspace.mem_submodule_iff _ x.rep_ne_zero).mpr (by rwa [x.mk_rep])
  rw [fundamentalPoint_def, fundamentalPoint_def, Projectivization.submodule_mk,
    Projectivization.submodule_mk, Submodule.mem_sup] at hmem
  obtain ⟨_, hu, _, hv, huv⟩ := hmem; obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hv
  refine ⟨α, β, fun h ↦ hxj ?_, fun h ↦ hxi ?_, huv.symm⟩
  · rw [h, zero_smul, zero_add] at huv
    rw [← x.mk_rep, fundamentalPoint_def, Projectivization.mk_eq_mk_iff']; exact ⟨β, huv⟩
  · rw [h, zero_smul, add_zero] at huv
    rw [← x.mk_rep, fundamentalPoint_def, Projectivization.mk_eq_mk_iff']; exact ⟨α, huv⟩
private lemma planarSide_bijective_aux {F : Type*} [Field F] {i j : Fin 3} {f : Fˣ → PG 2 F}
    (hf_inj : Function.Injective f) (hf_mem : ∀ a, f a ∈ edgeInterior (fundamentalPoint 2 F) i j)
    (hsurj : ∀ α β : F, α ≠ 0 → β ≠ 0 → ∃ a : Fˣ, ∀ x : PG 2 F,
      x.rep = α • (Pi.single i (1 : F) : Fin 3 → F) + β • Pi.single j 1 → f a = x) :
    Function.Bijective
      (fun a : Fˣ ↦ (⟨f a, hf_mem a⟩ : edgeInterior (fundamentalPoint 2 F) i j)) := by
  refine ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨α, β, hα, hβ, hxrep⟩ := rep_decomp_of_mem_edgeInterior hx
  obtain ⟨a, ha⟩ := hsurj α β hα hβ; exact ⟨a, Subtype.ext (ha x hxrep)⟩
private lemma range_eq_edgeInterior_of_surj {F : Type*} [Field F] {i j : Fin 3}
    {f : Fˣ → PG 2 F} (hf : ∀ a, f a ∈ edgeInterior (fundamentalPoint 2 F) i j)
    (e : Fˣ ≃ edgeInterior (fundamentalPoint 2 F) i j) (he : ∀ a, (e a : PG 2 F) = f a) :
    Set.range f = edgeInterior (fundamentalPoint 2 F) i j := by
  ext x; refine ⟨by rintro ⟨a, rfl⟩; exact hf a, fun hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := e.surjective ⟨x, hx⟩; exact ⟨a, by rw [← he a]; exact congrArg Subtype.val ha⟩
private lemma eq_mk_of_inv_rep {F : Type*} [Field F] {v : Fin 3 → F} (hv : v ≠ 0) {x : PG 2 F}
    (α : F) (h : α⁻¹ • x.rep = v) : Projectivization.mk F v hv = x := by
  rw [← x.mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨α⁻¹, h⟩
theorem planarSidePoint12_bijective (F : Type*) [Field F] :
    Function.Bijective (fun a : Fˣ ↦ (⟨planarSidePoint12 a, planarSidePoint12_mem_edgeInterior a⟩ :
      edgeInterior (fundamentalPoint 2 F) 0 1)) :=
  planarSide_bijective_aux injective_planarSidePoint12 planarSidePoint12_mem_edgeInterior
    fun α β hα hβ ↦ ⟨Units.mk0 (-(α⁻¹ * β)) (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hα) hβ)),
      fun x hx ↦ eq_mk_of_inv_rep _ α
        (by rw [hx]; ext k; fin_cases k <;> simp [inv_mul_cancel₀ hα])⟩
/-- Bijective $F^\times$-parametrization of `edgeInterior (fundamentalPoint 2 F) 0 1`. -/
@[expose] noncomputable def planarSidePoint12Equiv (F : Type*) [Field F] :
    Fˣ ≃ edgeInterior (fundamentalPoint 2 F) 0 1 :=
  Equiv.ofBijective _ (planarSidePoint12_bijective F)
@[simp] theorem planarSidePoint12Equiv_apply {F : Type*} [Field F] (a : Fˣ) :
    (planarSidePoint12Equiv F a : PG 2 F) = planarSidePoint12 a := rfl
@[simp] theorem range_planarSidePoint12 {F : Type*} [Field F] :
    Set.range (planarSidePoint12 (F := F)) = edgeInterior (fundamentalPoint 2 F) 0 1 :=
  range_eq_edgeInterior_of_surj planarSidePoint12_mem_edgeInterior (planarSidePoint12Equiv F)
    planarSidePoint12Equiv_apply
theorem planarSidePoint23_bijective (F : Type*) [Field F] :
    Function.Bijective (fun b : Fˣ ↦ (⟨planarSidePoint23 b, planarSidePoint23_mem_edgeInterior b⟩ :
      edgeInterior (fundamentalPoint 2 F) 1 2)) :=
  planarSide_bijective_aux injective_planarSidePoint23 planarSidePoint23_mem_edgeInterior
    fun α β hα hβ ↦ ⟨Units.mk0 (α⁻¹ * β) (mul_ne_zero (inv_ne_zero hα) hβ), fun x hx ↦
      eq_mk_of_inv_rep _ α (by rw [hx]; ext k; fin_cases k <;> simp [inv_mul_cancel₀ hα])⟩
/-- Bijective $F^\times$-parametrization of `edgeInterior (fundamentalPoint 2 F) 1 2`. -/
@[expose] noncomputable def planarSidePoint23Equiv (F : Type*) [Field F] :
    Fˣ ≃ edgeInterior (fundamentalPoint 2 F) 1 2 :=
  Equiv.ofBijective _ (planarSidePoint23_bijective F)
@[simp] theorem planarSidePoint23Equiv_apply {F : Type*} [Field F] (b : Fˣ) :
    (planarSidePoint23Equiv F b : PG 2 F) = planarSidePoint23 b := rfl
@[simp] theorem range_planarSidePoint23 {F : Type*} [Field F] :
    Set.range (planarSidePoint23 (F := F)) = edgeInterior (fundamentalPoint 2 F) 1 2 :=
  range_eq_edgeInterior_of_surj planarSidePoint23_mem_edgeInterior (planarSidePoint23Equiv F)
    planarSidePoint23Equiv_apply
theorem planarSidePoint13_bijective (F : Type*) [Field F] :
    Function.Bijective (fun c : Fˣ ↦ (⟨planarSidePoint13 c, planarSidePoint13_mem_edgeInterior c⟩ :
      edgeInterior (fundamentalPoint 2 F) 0 2)) :=
  planarSide_bijective_aux injective_planarSidePoint13 planarSidePoint13_mem_edgeInterior
    fun α β hα hβ ↦ ⟨Units.mk0 (α⁻¹ * β) (mul_ne_zero (inv_ne_zero hα) hβ), fun x hx ↦
      eq_mk_of_inv_rep _ α (by rw [hx]; ext k; fin_cases k <;> simp [inv_mul_cancel₀ hα])⟩
/-- Bijective $F^\times$-parametrization of `edgeInterior (fundamentalPoint 2 F) 0 2`. -/
@[expose] noncomputable def planarSidePoint13Equiv (F : Type*) [Field F] :
    Fˣ ≃ edgeInterior (fundamentalPoint 2 F) 0 2 :=
  Equiv.ofBijective _ (planarSidePoint13_bijective F)
@[simp] theorem planarSidePoint13Equiv_apply {F : Type*} [Field F] (c : Fˣ) :
    (planarSidePoint13Equiv F c : PG 2 F) = planarSidePoint13 c := rfl
@[simp] theorem range_planarSidePoint13 {F : Type*} [Field F] :
    Set.range (planarSidePoint13 (F := F)) = edgeInterior (fundamentalPoint 2 F) 0 2 :=
  range_eq_edgeInterior_of_surj planarSidePoint13_mem_edgeInterior (planarSidePoint13Equiv F)
    planarSidePoint13Equiv_apply

/-- Points on `simplexEdges (fundamentalPoint 2 F)` are fundamental points or open-edge points. -/
theorem mem_simplexEdges_pg_two_iff {F : Type*} [Field F] {x : PG 2 F} :
    x ∈ simplexEdges (fundamentalPoint 2 F) ↔ x ∈ Set.range (fundamentalPoint 2 F) ∨
      x ∈ edgeInterior (fundamentalPoint 2 F) 0 1 ∨ x ∈ edgeInterior (fundamentalPoint 2 F) 1 2 ∨
        x ∈ edgeInterior (fundamentalPoint 2 F) 0 2 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨i, j, hij, hxij⟩ := mem_simplexEdges_iff.mp hx
    by_cases hxi : x = fundamentalPoint 2 F i; · exact Or.inl ⟨i, hxi.symm⟩
    by_cases hxj : x = fundamentalPoint 2 F j; · exact Or.inl ⟨j, hxj.symm⟩
    have hmem := mem_edgeInterior_iff.mpr ⟨hxij, hxi, hxj⟩
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · exact Or.inr (Or.inl hmem)
    · exact Or.inr (Or.inr (Or.inr hmem))
    · rw [edgeInterior_comm] at hmem; exact Or.inr (Or.inl hmem)
    · exact Or.inr (Or.inr (Or.inl hmem))
    · rw [edgeInterior_comm] at hmem; exact Or.inr (Or.inr (Or.inr hmem))
    · rw [edgeInterior_comm] at hmem; exact Or.inr (Or.inr (Or.inl hmem))
  · rcases hx with ⟨i, rfl⟩ | h01 | h12 | h02 <;> [exact mem_simplexEdges_iff.mpr ⟨i, i + 1,
      by fin_cases i <;> decide, Projectivization.mem_joinLine_left _ _⟩;
      exact mem_simplexEdges_iff.mpr ⟨0, 1, by decide, (mem_edgeInterior_iff.mp h01).1⟩;
      exact mem_simplexEdges_iff.mpr ⟨1, 2, by decide, (mem_edgeInterior_iff.mp h12).1⟩;
      exact mem_simplexEdges_iff.mpr ⟨0, 2, by decide, (mem_edgeInterior_iff.mp h02).1⟩]

/-- The union $\{P_1(a) : a \in A\} \cup \{P_2(b) : b \in B\} \cup \{P_3(c) : c \in C\}$. -/
@[expose] def planarSideSet {F : Type*} [Field F] (A B C : Set Fˣ) : Set (PG 2 F) :=
  (planarSidePoint12 '' A) ∪ (planarSidePoint23 '' B) ∪ (planarSidePoint13 '' C)
theorem planarSideSet_def {F : Type*} [Field F] (A B C : Set Fˣ) :
    planarSideSet A B C =
      (planarSidePoint12 '' A) ∪ (planarSidePoint23 '' B) ∪ (planarSidePoint13 '' C) := rfl
/-- The union of `planarSideSet A B C` with the three fundamental points of $\mathrm{PG}(2, F)$. -/
@[expose] def planarQuasiArcSet {F : Type*} [Field F] (A B C : Set Fˣ) : Set (PG 2 F) :=
  planarSideSet A B C ∪ Set.range (fundamentalPoint 2 F)
theorem planarQuasiArcSet_def {F : Type*} [Field F] (A B C : Set Fˣ) :
    planarQuasiArcSet A B C = planarSideSet A B C ∪ Set.range (fundamentalPoint 2 F) := rfl
theorem planarSideSet_subset_planarQuasiArcSet {F : Type*} [Field F] (A B C : Set Fˣ) :
    planarSideSet A B C ⊆ planarQuasiArcSet A B C := Set.subset_union_left
theorem fundamentalPoint_mem_planarQuasiArcSet {F : Type*} [Field F] (A B C : Set Fˣ)
    (i : Fin 3) : fundamentalPoint 2 F i ∈ planarQuasiArcSet A B C := Or.inr (Set.mem_range_self i)
theorem planarQuasiArcSet_subset_simplexEdges {F : Type*} [Field F] (A B C : Set Fˣ) :
    planarQuasiArcSet A B C ⊆ simplexEdges (fundamentalPoint 2 F) := fun _ hx ↦
  mem_simplexEdges_pg_two_iff.mpr <| by
    rcases hx with ((⟨a, _, rfl⟩ | ⟨b, _, rfl⟩) | ⟨c, _, rfl⟩) | ⟨i, rfl⟩ <;> [
      exact Or.inr (Or.inl (planarSidePoint12_mem_edgeInterior a));
      exact Or.inr (Or.inr (Or.inl (planarSidePoint23_mem_edgeInterior b)));
      exact Or.inr (Or.inr (Or.inr (planarSidePoint13_mem_edgeInterior c))); exact Or.inl ⟨i, rfl⟩]
@[simp] theorem mem_planarSideSet_12_iff {F : Type*} [Field F] {A B C : Set Fˣ} {a : Fˣ} :
    planarSidePoint12 a ∈ planarSideSet A B C ↔ a ∈ A :=
  ⟨fun h ↦ by rcases h with (⟨_, ha', h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;>
    [exact planarSidePoint12_inj.mp h ▸ ha';
     exact absurd h.symm (planarSidePoint12_ne_planarSidePoint23 _ _);
     exact absurd h.symm (planarSidePoint12_ne_planarSidePoint13 _ _)],
   fun ha ↦ Or.inl (Or.inl ⟨a, ha, rfl⟩)⟩
@[simp] theorem mem_planarSideSet_23_iff {F : Type*} [Field F] {A B C : Set Fˣ} {b : Fˣ} :
    planarSidePoint23 b ∈ planarSideSet A B C ↔ b ∈ B :=
  ⟨fun h ↦ by rcases h with (⟨_, _, h⟩ | ⟨_, hb', h⟩) | ⟨_, _, h⟩ <;>
    [exact absurd h (planarSidePoint12_ne_planarSidePoint23 _ _);
     exact planarSidePoint23_inj.mp h ▸ hb';
     exact absurd h.symm (planarSidePoint23_ne_planarSidePoint13 _ _)],
   fun hb ↦ Or.inl (Or.inr ⟨b, hb, rfl⟩)⟩
@[simp] theorem mem_planarSideSet_13_iff {F : Type*} [Field F] {A B C : Set Fˣ} {c : Fˣ} :
    planarSidePoint13 c ∈ planarSideSet A B C ↔ c ∈ C :=
  ⟨fun h ↦ by rcases h with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, hc', h⟩ <;>
    [exact absurd h (planarSidePoint12_ne_planarSidePoint13 _ _);
     exact absurd h (planarSidePoint23_ne_planarSidePoint13 _ _);
     exact planarSidePoint13_inj.mp h ▸ hc'],
   fun hc ↦ Or.inr ⟨c, hc, rfl⟩⟩
private lemma planarSideSet_inter_edgeInterior_aux {F : Type*} [Field F] (A B C U : Set Fˣ)
    {i j : Fin 3} (f : Fˣ → PG 2 F) (hr : Set.range f = edgeInterior (fundamentalPoint 2 F) i j)
    (hmem : ∀ x, f x ∈ planarSideSet A B C ↔ x ∈ U)
    (he : ∀ x, f x ∈ edgeInterior (fundamentalPoint 2 F) i j) :
    planarSideSet A B C ∩ edgeInterior (fundamentalPoint 2 F) i j = f '' U := by
  ext x; refine ⟨fun ⟨hxS, hxE⟩ ↦ ?_, fun ⟨u, hu, h⟩ ↦ ⟨h ▸ (hmem u).mpr hu, h ▸ he u⟩⟩
  rw [← hr] at hxE; obtain ⟨u, rfl⟩ := hxE; exact ⟨u, (hmem u).mp hxS, rfl⟩
@[simp] theorem planarSideSet_inter_edgeInterior_01 {F : Type*} [Field F] (A B C : Set Fˣ) :
    planarSideSet A B C ∩ edgeInterior (fundamentalPoint 2 F) 0 1 = planarSidePoint12 '' A :=
  planarSideSet_inter_edgeInterior_aux A B C A planarSidePoint12 range_planarSidePoint12
    (fun _ ↦ mem_planarSideSet_12_iff) planarSidePoint12_mem_edgeInterior
@[simp] theorem planarSideSet_inter_edgeInterior_12 {F : Type*} [Field F] (A B C : Set Fˣ) :
    planarSideSet A B C ∩ edgeInterior (fundamentalPoint 2 F) 1 2 = planarSidePoint23 '' B :=
  planarSideSet_inter_edgeInterior_aux A B C B planarSidePoint23 range_planarSidePoint23
    (fun _ ↦ mem_planarSideSet_23_iff) planarSidePoint23_mem_edgeInterior
@[simp] theorem planarSideSet_inter_edgeInterior_02 {F : Type*} [Field F] (A B C : Set Fˣ) :
    planarSideSet A B C ∩ edgeInterior (fundamentalPoint 2 F) 0 2 = planarSidePoint13 '' C :=
  planarSideSet_inter_edgeInterior_aux A B C C planarSidePoint13 range_planarSidePoint13
    (fun _ ↦ mem_planarSideSet_13_iff) planarSidePoint13_mem_edgeInterior
private lemma union_range_inter_edgeInterior {F : Type*} [Field F] (S : Set (PG 2 F))
    (i j : Fin 3) :
    (S ∪ Set.range (fundamentalPoint 2 F)) ∩ edgeInterior (fundamentalPoint 2 F) i j =
      S ∩ edgeInterior (fundamentalPoint 2 F) i j := by
  rw [Set.union_inter_distrib_right,
    (disjoint_edgeInterior_range (independent_fundamentalPoint 2 F)).symm.inter_eq, Set.union_empty]
@[simp] theorem planarQuasiArcSet_inter_edgeInterior_01 {F : Type*} [Field F] (A B C : Set Fˣ) :
    planarQuasiArcSet A B C ∩ edgeInterior (fundamentalPoint 2 F) 0 1 = planarSidePoint12 '' A := by
  rw [planarQuasiArcSet_def, union_range_inter_edgeInterior, planarSideSet_inter_edgeInterior_01]
@[simp] theorem planarQuasiArcSet_inter_edgeInterior_12 {F : Type*} [Field F] (A B C : Set Fˣ) :
    planarQuasiArcSet A B C ∩ edgeInterior (fundamentalPoint 2 F) 1 2 = planarSidePoint23 '' B := by
  rw [planarQuasiArcSet_def, union_range_inter_edgeInterior, planarSideSet_inter_edgeInterior_12]
@[simp] theorem planarQuasiArcSet_inter_edgeInterior_02 {F : Type*} [Field F] (A B C : Set Fˣ) :
    planarQuasiArcSet A B C ∩ edgeInterior (fundamentalPoint 2 F) 0 2 = planarSidePoint13 '' C := by
  rw [planarQuasiArcSet_def, union_range_inter_edgeInterior, planarSideSet_inter_edgeInterior_02]
theorem planarQuasiArcSet_eq_iff {F : Type*} [Field F] {A₁ B₁ C₁ A₂ B₂ C₂ : Set Fˣ} :
    planarQuasiArcSet A₁ B₁ C₁ = planarQuasiArcSet A₂ B₂ C₂ ↔ A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have h1 := congrArg (· ∩ edgeInterior (fundamentalPoint 2 F) 0 1) h
  have h2 := congrArg (· ∩ edgeInterior (fundamentalPoint 2 F) 1 2) h
  have h3 := congrArg (· ∩ edgeInterior (fundamentalPoint 2 F) 0 2) h
  simp only [planarQuasiArcSet_inter_edgeInterior_01, planarQuasiArcSet_inter_edgeInterior_12,
    planarQuasiArcSet_inter_edgeInterior_02] at h1 h2 h3
  exact ⟨injective_planarSidePoint12.image_injective h1,
    injective_planarSidePoint23.image_injective h2, injective_planarSidePoint13.image_injective h3⟩
private lemma subset_planarQuasiArcSet_preimage {F : Type*} [Field F] {S : Set (PG 2 F)}
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F)) : S ⊆ planarQuasiArcSet
      (planarSidePoint12 ⁻¹' S) (planarSidePoint23 ⁻¹' S) (planarSidePoint13 ⁻¹' S) := by
  intro x hx; rcases mem_simplexEdges_pg_two_iff.mp (hS hx) with ⟨i, rfl⟩ | h01 | h12 | h02
  · exact Or.inr ⟨i, rfl⟩
  · rw [← range_planarSidePoint12] at h01; obtain ⟨a, rfl⟩ := h01
    exact Or.inl (Or.inl (Or.inl ⟨a, hx, rfl⟩))
  · rw [← range_planarSidePoint23] at h12; obtain ⟨b, rfl⟩ := h12
    exact Or.inl (Or.inl (Or.inr ⟨b, hx, rfl⟩))
  · rw [← range_planarSidePoint13] at h02; obtain ⟨c, rfl⟩ := h02
    exact Or.inl (Or.inr ⟨c, hx, rfl⟩)

/-- Every $S \subseteq \mathrm{simplexEdges}(P)$ containing the fundamental points decomposes
uniquely as `planarQuasiArcSet A B C`. -/
theorem exists_unique_planarQuasiArcSet_of_subset_simplexEdges {F : Type*} [Field F]
    {S : Set (PG 2 F)} (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F)) :
    ∃! t : Set Fˣ × Set Fˣ × Set Fˣ, S = planarQuasiArcSet t.1 t.2.1 t.2.2 := by
  have hEq : S = planarQuasiArcSet
      (planarSidePoint12 ⁻¹' S) (planarSidePoint23 ⁻¹' S) (planarSidePoint13 ⁻¹' S) :=
    Set.Subset.antisymm (subset_planarQuasiArcSet_preimage hS) fun x hx ↦ by
      rcases hx with ((⟨_, ha, rfl⟩ | ⟨_, hb, rfl⟩) | ⟨_, hc, rfl⟩) | ⟨i, rfl⟩ <;>
        first | assumption | exact hP i
  refine ⟨(planarSidePoint12 ⁻¹' S, planarSidePoint23 ⁻¹' S, planarSidePoint13 ⁻¹' S), hEq,
    fun t' ht' ↦ ?_⟩
  rcases planarQuasiArcSet_eq_iff.mp (hEq.symm.trans ht') with ⟨hA, hB, hC⟩
  exact Prod.ext hA.symm (Prod.ext hB.symm hC.symm)

/-! ### Collinearity Determinant and General-Line Incidence -/

/-- The $3 \times 3$ coordinate matrix whose rows are $P_1(a), P_2(b), P_3(c)$. -/
@[expose] def planarSideCollinearMatrix {F : Type*} [Field F] (a b c : Fˣ) :
    Matrix (Fin 3) (Fin 3) F := Matrix.of ![![1, -(a : F), 0], ![0, 1, (b : F)], ![1, 0, (c : F)]]
theorem planarSideCollinearMatrix_def {F : Type*} [Field F] (a b c : Fˣ) :
    planarSideCollinearMatrix a b c =
      Matrix.of ![![1, -(a : F), 0], ![0, 1, (b : F)], ![1, 0, (c : F)]] := rfl
theorem det_planarSideCollinearMatrix {F : Type*} [Field F] (a b c : Fˣ) :
    (planarSideCollinearMatrix a b c).det = (c : F) - (a : F) * (b : F) := by
  rw [planarSideCollinearMatrix_def, Matrix.det_fin_three]; simp; ring
theorem det_planarSideCollinearMatrix_eq_zero_iff {F : Type*} [Field F] (a b c : Fˣ) :
    (planarSideCollinearMatrix a b c).det = 0 ↔ c = a * b := by
  rw [det_planarSideCollinearMatrix, sub_eq_zero, Units.ext_iff, Units.val_mul]
@[simp] theorem planarSidePoint12_mem_coordHyperplane_iff {F : Type*} [Field F] (u : Fin 3 → Fˣ)
    (a : Fˣ) : planarSidePoint12 a ∈ coordHyperplane (fun i ↦ (u i : F)) ↔ a = u 0 * (u 1)⁻¹ := by
  rw [planarSidePoint12_def, mem_coordHyperplane_mk_iff, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one,
    mul_neg, mul_zero, add_zero, Units.ext_iff, Units.val_mul, Units.val_inv_eq_inv_val]
  exact ⟨fun h ↦ by field_simp [(u 1).ne_zero]; linear_combination -h,
    fun h ↦ by rw [h]; field_simp [(u 1).ne_zero]; ring⟩
@[simp] theorem planarSidePoint23_mem_coordHyperplane_iff {F : Type*} [Field F] (u : Fin 3 → Fˣ)
    (b : Fˣ) :
    planarSidePoint23 b ∈ coordHyperplane (fun i ↦ (u i : F)) ↔ b = -(u 1 * (u 2)⁻¹) := by
  rw [planarSidePoint23_def, mem_coordHyperplane_mk_iff, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
    zero_add, mul_one, Units.ext_iff, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val]
  exact ⟨fun h ↦ by field_simp [(u 2).ne_zero]; linear_combination h,
    fun h ↦ by rw [h]; field_simp [(u 2).ne_zero]; ring⟩
@[simp] theorem planarSidePoint13_mem_coordHyperplane_iff {F : Type*} [Field F] (u : Fin 3 → Fˣ)
    (c : Fˣ) :
    planarSidePoint13 c ∈ coordHyperplane (fun i ↦ (u i : F)) ↔ c = -(u 0 * (u 2)⁻¹) := by
  rw [planarSidePoint13_def, mem_coordHyperplane_mk_iff, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one,
    mul_zero, add_zero, Units.ext_iff, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val]
  exact ⟨fun h ↦ by field_simp [(u 2).ne_zero]; linear_combination h,
    fun h ↦ by rw [h]; field_simp [(u 2).ne_zero]; ring⟩
private noncomputable def secantGeneralLine {F : Type*} [Field F] (a b : Fˣ) :
    Projectivization.Subspace F (Fin 3 → F) :=
  coordHyperplane (fun i ↦ ((![a * b, b, -1] : Fin 3 → Fˣ) i : F))
private lemma isGeneralLine_secantGeneralLine {F : Type*} [Field F] (a b : Fˣ) :
    IsGeneralLine (fundamentalPoint 2 F) (secantGeneralLine a b) := by
  rw [isGeneralLine_iff, isProjectiveLine_iff_isHyperplane_pg_two, ← isGeneralHyperplane_iff,
    isGeneralHyperplane_fundamentalPoint_iff]; exact ⟨![a * b, b, -1], rfl⟩
private lemma mem_secantGeneralLine_12 {F : Type*} [Field F] (a b : Fˣ) :
    planarSidePoint12 a ∈ secantGeneralLine a b := by
  rw [secantGeneralLine, planarSidePoint12_mem_coordHyperplane_iff]; simp [mul_assoc]
private lemma mem_secantGeneralLine_23 {F : Type*} [Field F] (a b : Fˣ) :
    planarSidePoint23 b ∈ secantGeneralLine a b := by
  rw [secantGeneralLine, planarSidePoint23_mem_coordHyperplane_iff]; simp
private lemma mem_secantGeneralLine_13_iff {F : Type*} [Field F] (a b c : Fˣ) :
    planarSidePoint13 c ∈ secantGeneralLine a b ↔ c = a * b := by
  rw [secantGeneralLine, planarSidePoint13_mem_coordHyperplane_iff]; simp

/-- $P_1(a), P_2(b), P_3(c)$ lie on a common general line if and only if $c = ab$. -/
theorem exists_isGeneralLine_mem_planarSidePoints_iff {F : Type*} [Field F] (a b c : Fˣ) :
    (∃ L : Projectivization.Subspace F (Fin 3 → F), IsGeneralLine (fundamentalPoint 2 F) L ∧
      planarSidePoint12 a ∈ L ∧ planarSidePoint23 b ∈ L ∧ planarSidePoint13 c ∈ L) ↔ c = a * b := by
  refine ⟨fun ⟨L, hL, ha, hb, hc⟩ ↦ ?_, fun h ↦ h ▸ ⟨secantGeneralLine a b,
    isGeneralLine_secantGeneralLine a b, mem_secantGeneralLine_12 a b,
    mem_secantGeneralLine_23 a b, (mem_secantGeneralLine_13_iff a b (a * b)).mpr rfl⟩⟩
  obtain ⟨u, rfl⟩ := (isGeneralHyperplane_fundamentalPoint_iff L).mp
    ⟨isProjectiveLine_iff_isHyperplane_pg_two.mp hL.1, hL.2⟩
  rw [planarSidePoint12_mem_coordHyperplane_iff] at ha
  rw [planarSidePoint23_mem_coordHyperplane_iff] at hb
  rw [planarSidePoint13_mem_coordHyperplane_iff] at hc
  rw [hc, ha, hb]; ext; simp [Units.val_inv_eq_inv_val]

/-- $P_1(a), P_2(b), P_3(c)$ are collinear if and only if $c = ab$. -/
theorem isCollinear_planarSidePoints_iff {F : Type*} [Field F] (a b c : Fˣ) :
    Projectivization.IsCollinear
        ({planarSidePoint12 a, planarSidePoint23 b, planarSidePoint13 c} : Set (PG 2 F)) ↔
      c = a * b := by
  refine ⟨fun hcol ↦ ?_, fun hcab ↦ ?_⟩
  · rw [Projectivization.IsCollinear_iff] at hcol; obtain ⟨M, _, hM2, hsub⟩ := hcol
    let J := Projectivization.joinLine (planarSidePoint12 a) (planarSidePoint23 b)
    have hJle : J ≤ M := Projectivization.joinLine_le_iff.mpr
      ⟨hsub (Set.mem_insert _ _), hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
    have hJ_dim : Module.finrank F J.submodule = 2 :=
      Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
        (planarSidePoint12_ne_planarSidePoint23 a b)
    have := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hJle)
    have hM_eq_J : M = J := Projectivization.Subspace.submodule.injective
      (Submodule.eq_of_le_of_finrank_eq
        (Projectivization.Subspace.submodule.monotone hJle) (by omega)).symm
    have hS_eq_J : secantGeneralLine a b = J := Projectivization.Subspace.submodule.injective
      (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone
        (Projectivization.joinLine_le_iff.mpr
          ⟨mem_secantGeneralLine_12 a b, mem_secantGeneralLine_23 a b⟩))
        (by rw [hJ_dim, (isGeneralLine_secantGeneralLine a b).1])).symm
    exact (mem_secantGeneralLine_13_iff a b c).mp (by rw [hS_eq_J, ← hM_eq_J]; exact hsub (by simp))
  · subst hcab; rw [Projectivization.IsCollinear_iff]
    refine ⟨secantGeneralLine a b, inferInstance, by rw [(isGeneralLine_secantGeneralLine a b).1],
      fun x hx ↦ ?_⟩
    rcases hx with rfl | rfl | rfl <;> [exact mem_secantGeneralLine_12 a b;
      exact mem_secantGeneralLine_23 a b; exact (mem_secantGeneralLine_13_iff a b (a * b)).mpr rfl]

/-! ### Reduction Lemma (`prop:reduction`) and Triangle-Side Bound -/

/-- **Reduction Lemma** (part 1): `planarSideSet A B C` is a weak arc in
$\mathrm{PG}(2, F)$ iff $(A \cdot B) \cap C = \varnothing$. -/
theorem isWeakArc_planarSideSet_iff {F : Type*} [Field F] (A B C : Set Fˣ) :
    IsWeakArc (fundamentalPoint 2 F) (planarSideSet A B C) ↔ Disjoint (A * B) C := by
  classical
  refine ⟨fun hwa ↦ Set.disjoint_left.mpr fun x hxAB hxC ↦ ?_, fun hdisj H hH ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hxAB; let L := secantGeneralLine a b
    have hL : IsGeneralHyperplane (fundamentalPoint 2 F) L :=
      ⟨isProjectiveLine_iff_isHyperplane_pg_two.mp (isGeneralLine_secantGeneralLine a b).1,
        (isGeneralLine_secantGeneralLine a b).2⟩
    let T : Finset (PG 2 F) := {planarSidePoint12 a, planarSidePoint23 b, planarSidePoint13 (a * b)}
    have h_eq : (L : Set (PG 2 F)) ∩ planarSideSet A B C = (T : Set (PG 2 F)) := by
      ext p; simp only [Set.mem_inter_iff, SetLike.mem_coe, L, T, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hpL, hpS⟩ ↦ ?_, fun hpT ↦ ?_⟩
      · rcases hpS with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩)
        · rw [secantGeneralLine, planarSidePoint12_mem_coordHyperplane_iff] at hpL
          simp [hpL, mul_assoc]
        · rw [secantGeneralLine, planarSidePoint23_mem_coordHyperplane_iff] at hpL; simp [hpL]
        · rw [secantGeneralLine, planarSidePoint13_mem_coordHyperplane_iff] at hpL; simp [hpL]
      · rcases hpT with rfl | rfl | rfl <;>
          [exact ⟨mem_secantGeneralLine_12 a b, Or.inl (Or.inl ⟨a, ha, rfl⟩)⟩;
           exact ⟨mem_secantGeneralLine_23 a b, Or.inl (Or.inr ⟨b, hb, rfl⟩)⟩;
           exact ⟨(mem_secantGeneralLine_13_iff a b (a * b)).mpr rfl, Or.inr ⟨a * b, hxC, rfl⟩⟩]
    have hT_card : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by
        simp [planarSidePoint12_ne_planarSidePoint23, planarSidePoint12_ne_planarSidePoint13]),
        Finset.card_insert_of_notMem (by simp [planarSidePoint23_ne_planarSidePoint13]),
        Finset.card_singleton]
    have hbad : 3 ≤ Fintype.card (Fin 3) - 1 :=
      hT_card.symm.trans_le ((Set.ncard_coe_finset T).symm ▸ h_eq ▸ (hwa L hL).2)
    rw [Fintype.card_fin] at hbad; omega
  · obtain ⟨u, rfl⟩ := (isGeneralHyperplane_fundamentalPoint_iff H).mp hH
    let a₀ := u 0 * (u 1)⁻¹; let b₀ := -(u 1 * (u 2)⁻¹); let c₀ := -(u 0 * (u 2)⁻¹)
    have hc₀ : c₀ = a₀ * b₀ := (by
      ext; simp only [a₀, b₀, c₀, Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val]
      field_simp [(u 1).ne_zero, (u 2).ne_zero])
    let s := (coordHyperplane (fun i ↦ (u i : F)) : Set (PG 2 F)) ∩ planarSideSet A B C
    let tri : Set (PG 2 F) := {planarSidePoint12 a₀, planarSidePoint23 b₀, planarSidePoint13 c₀}
    have hs_sub : s ⊆ tri := fun x ⟨hxH, hxS⟩ ↦ by
      rcases hxS with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩)
      · rw [SetLike.mem_coe, planarSidePoint12_mem_coordHyperplane_iff] at hxH; simp [tri, hxH, a₀]
      · rw [SetLike.mem_coe, planarSidePoint23_mem_coordHyperplane_iff] at hxH; simp [tri, hxH, b₀]
      · rw [SetLike.mem_coe, planarSidePoint13_mem_coordHyperplane_iff] at hxH; simp [tri, hxH, c₀]
    have hs_ne : s ≠ tri := fun hst ↦ Set.disjoint_left.mp hdisj (hc₀ ▸ Set.mul_mem_mul
      (mem_planarSideSet_12_iff.mp (by rw [hst]; simp [tri] : planarSidePoint12 a₀ ∈ s).2)
      (mem_planarSideSet_23_iff.mp (by rw [hst]; simp [tri] : planarSidePoint23 b₀ ∈ s).2))
      (mem_planarSideSet_13_iff.mp (by rw [hst]; simp [tri] : planarSidePoint13 c₀ ∈ s).2)
    have htri_le : Set.ncard tri ≤ 3 := (Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) 1)
    have hlt := Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hs_sub, hs_ne⟩) (Set.toFinite tri)
    rw [Fintype.card_fin]
    exact ⟨(Set.toFinite tri).subset hs_sub, Nat.le_of_lt_succ (hlt.trans_le htri_le)⟩
@[simp] theorem isWeakArc_planarQuasiArcSet_iff {F : Type*} [Field F] (A B C : Set Fˣ) :
    IsWeakArc (fundamentalPoint 2 F) (planarQuasiArcSet A B C) ↔ Disjoint (A * B) C := by
  rw [planarQuasiArcSet_def, isWeakArc_union_range_iff, isWeakArc_planarSideSet_iff]

/-- `planarQuasiArcSet A B C` is a balanced quasi-arc of parameter $x$ iff $A \cdot B \cap C =
\varnothing$ and $|A| = |B| = |C| = x$. -/
theorem isBalancedQuasiArc_planarQuasiArcSet_iff {F : Type*} [Field F] [Finite F]
    {x : ℕ} {A B C : Set Fˣ} :
    IsBalancedQuasiArc (fundamentalPoint 2 F) x (planarQuasiArcSet A B C) ↔
      Disjoint (A * B) C ∧ Set.ncard A = x ∧ Set.ncard B = x ∧ Set.ncard C = x := by
  rw [isBalancedQuasiArc_iff, isWeakArc_planarQuasiArcSet_iff]
  refine ⟨fun ⟨hdisj, _, _, hbal⟩ ↦ ⟨hdisj,
      (by simpa [Set.ncard_image_of_injective _ injective_planarSidePoint12] using
        (hbal 0 1 (by decide)).2),
      (by simpa [Set.ncard_image_of_injective _ injective_planarSidePoint23] using
        (hbal 1 2 (by decide)).2),
      (by simpa [Set.ncard_image_of_injective _ injective_planarSidePoint13] using
        (hbal 0 2 (by decide)).2)⟩,
    fun ⟨hdisj, hA, hB, hC⟩ ↦ ⟨hdisj, fundamentalPoint_mem_planarQuasiArcSet A B C,
      planarQuasiArcSet_subset_simplexEdges A B C, fun i j hij ↦ ⟨Set.toFinite _, by
        fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
        all_goals first
          | (simp [Set.ncard_image_of_injective, injective_planarSidePoint12,
              injective_planarSidePoint23, injective_planarSidePoint13, hA, hB, hC]; done)
          | (rw [edgeInterior_comm]; simp [Set.ncard_image_of_injective,
              injective_planarSidePoint12, injective_planarSidePoint23,
              injective_planarSidePoint13, hA, hB, hC])⟩⟩⟩

/-- **Reduction Lemma** (set form): balanced quasi-arcs on triangle sides. -/
theorem exists_isBalancedQuasiArc_pg_two_iff {F : Type*} [Field F] [Finite F] {x : ℕ} :
    (∃ S : Set (PG 2 F), IsBalancedQuasiArc (fundamentalPoint 2 F) x S) ↔
      ∃ A B C : Set Fˣ,
        Set.ncard A = x ∧ Set.ncard B = x ∧ Set.ncard C = x ∧ Disjoint (A * B) C := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨A, B, C, hA, hB, hC, hdisj⟩ ↦
    ⟨planarQuasiArcSet A B C, isBalancedQuasiArc_planarQuasiArcSet_iff.mpr ⟨hdisj, hA, hB, hC⟩⟩⟩
  obtain ⟨⟨A, B, C⟩, hEq, _⟩ :=
    exists_unique_planarQuasiArcSet_of_subset_simplexEdges hS.2.1 hS.2.2.1
  rw [hEq, isBalancedQuasiArc_planarQuasiArcSet_iff] at hS
  exact ⟨A, B, C, hS.2.1, hS.2.2.1, hS.2.2.2, hS.1⟩

/-- **Reduction Lemma** (`Finset` form). -/
theorem exists_isBalancedQuasiArc_pg_two_iff_finset {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {x : ℕ} :
    (∃ S : Set (PG 2 F), IsBalancedQuasiArc (fundamentalPoint 2 F) x S) ↔
      ∃ A B C : Finset Fˣ, #A = x ∧ #B = x ∧ #C = x ∧ Disjoint (A * B) C := by
  have : Finite Fˣ := Finite.of_injective Units.val Units.val_injective
  rw [exists_isBalancedQuasiArc_pg_two_iff]
  refine ⟨fun ⟨A, B, C, hA, hB, hC, hdisj⟩ ↦ ⟨(Set.toFinite A).toFinset, (Set.toFinite B).toFinset,
    (Set.toFinite C).toFinset, by simpa [← Set.ncard_coe_finset] using hA,
    by simpa [← Set.ncard_coe_finset] using hB, by simpa [← Set.ncard_coe_finset] using hC,
    by rw [← Finset.disjoint_coe, Finset.coe_mul]; simpa using hdisj⟩,
    fun ⟨A, B, C, hA, hB, hC, hdisj⟩ ↦ ⟨A, B, C, by simpa [Set.ncard_coe_finset] using hA,
      by simpa [Set.ncard_coe_finset] using hB, by simpa [Set.ncard_coe_finset] using hC,
      by simpa [← Finset.coe_mul, Finset.disjoint_coe] using hdisj⟩⟩

/-- **Reduction Lemma** (product-cardinality form). -/
theorem exists_isBalancedQuasiArc_pg_two_iff_mul_card {F : Type*} [Field F] [Fintype F] {x : ℕ} :
    (∃ S : Set (PG 2 F), IsBalancedQuasiArc (fundamentalPoint 2 F) x S) ↔ ∃ A B : Set Fˣ,
      Set.ncard A = x ∧ Set.ncard B = x ∧ Set.ncard (A * B) + x ≤ Fintype.card F - 1 := by
  classical
  rw [exists_isBalancedQuasiArc_pg_two_iff]
  refine ⟨fun ⟨A, B, C, hA, hB, hC, hdisj⟩ ↦ ⟨A, B, hA, hB, ?_⟩, fun ⟨A, B, hA, hB, hle⟩ ↦ ?_⟩
  · have hsum := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    have hle_univ := Set.ncard_le_ncard (Set.subset_univ ((A * B) ∪ C)) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_units, hsum, hC] at hle_univ
  · let AB' := (Set.toFinite (A * B)).toFinset
    obtain ⟨C', hC'sub, hC'card⟩ := Finset.exists_subset_card_eq (by
      rw [Finset.card_compl, Fintype.card_units, show #AB' = Set.ncard (A * B) from
        (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset])]; omega : x ≤ #AB'ᶜ)
    refine ⟨A, B, (C' : Set Fˣ), hA, hB, by simpa [Set.ncard_coe_finset] using hC'card, ?_⟩
    rw [Set.disjoint_right]; intro z hzC hzAB
    have hz1 := Finset.mem_compl.mp (hC'sub (Finset.mem_coe.mp hzC))
    rw [Set.Finite.mem_toFinset] at hz1; exact hz1 hzAB
theorem exists_isBalancedQuasiArc_pg_two_iff_mul_card_sub {F : Type*} [Field F] [Fintype F]
    {x : ℕ} : (∃ S : Set (PG 2 F), IsBalancedQuasiArc (fundamentalPoint 2 F) x S) ↔ ∃ A B : Set Fˣ,
      Set.ncard A = x ∧ Set.ncard B = x ∧ Set.ncard (A * B) ≤ Fintype.card F - 1 - x := by
  classical
  rw [exists_isBalancedQuasiArc_pg_two_iff_mul_card]
  refine ⟨fun ⟨A, B, hA, hB, hle⟩ ↦ ⟨A, B, hA, hB, by omega⟩, fun ⟨A, B, hA, hB, hle⟩ ↦ ?_⟩
  have hx := Set.ncard_le_ncard (Set.subset_univ A) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_units, hA] at hx
  exact ⟨A, B, hA, hB, by omega⟩

/-- Triangle-side weak arc from $A = B = F^\times, C = \varnothing$ of size $2|F| + 1$. -/
theorem isWeakArc_planarQuasiArcSet_univ_univ_empty (F : Type*) [Field F] [Fintype F] :
    IsWeakArc (fundamentalPoint 2 F)
        (planarQuasiArcSet (Set.univ : Set Fˣ) (Set.univ : Set Fˣ) ∅) ∧
      planarQuasiArcSet (Set.univ : Set Fˣ) (Set.univ : Set Fˣ) ∅ ⊆
        simplexEdges (fundamentalPoint 2 F) ∧
      Set.ncard (planarQuasiArcSet (Set.univ : Set Fˣ) (Set.univ : Set Fˣ) ∅) =
        2 * Fintype.card F + 1 := by
  classical
  refine ⟨(isWeakArc_planarQuasiArcSet_iff _ _ _).mpr (Set.disjoint_empty _),
    planarQuasiArcSet_subset_simplexEdges _ _ _, ?_⟩
  rw [planarQuasiArcSet_def, planarSideSet_def, Set.image_empty, Set.union_empty]
  have h12 : Disjoint (planarSidePoint12 '' (Set.univ : Set Fˣ))
      (planarSidePoint23 '' (Set.univ : Set Fˣ)) := Set.disjoint_left.mpr fun _ ⟨a, _, ha⟩
    ⟨b, _, hb⟩ ↦ planarSidePoint12_ne_planarSidePoint23 a b (ha.trans hb.symm)
  have hr : Disjoint ((planarSidePoint12 '' (Set.univ : Set Fˣ)) ∪
      (planarSidePoint23 '' (Set.univ : Set Fˣ))) (Set.range (fundamentalPoint 2 F)) :=
    Set.disjoint_union_left.mpr
      ⟨(disjoint_edgeInterior_range (independent_fundamentalPoint 2 F)).mono_left
        (by rintro _ ⟨a, _, rfl⟩; exact planarSidePoint12_mem_edgeInterior a),
      (disjoint_edgeInterior_range (independent_fundamentalPoint 2 F)).mono_left
        (by rintro _ ⟨b, _, rfl⟩; exact planarSidePoint23_mem_edgeInterior b)⟩
  rw [Set.ncard_union_eq hr (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq h12 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ injective_planarSidePoint12,
    Set.ncard_image_of_injective _ injective_planarSidePoint23,
    Set.ncard_range_of_injective (injective_fundamentalPoint 2 F),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_fin]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; omega

/-- Every weak arc contained in the triangle sides has size at most $2|F| + 1$. -/
theorem ncard_le_two_mul_card_add_one_of_subset_simplexEdges {F : Type*} [Field F] [Fintype F]
    {S : Set (PG 2 F)} (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (hwa : IsWeakArc (fundamentalPoint 2 F) S) : Set.ncard S ≤ 2 * Fintype.card F + 1 := by
  classical
  set A := planarSidePoint12 ⁻¹' S
  set B := planarSidePoint23 ⁻¹' S; set C := planarSidePoint13 ⁻¹' S
  have hdisj : Disjoint (A * B) C := (isWeakArc_planarSideSet_iff A B C).mp
    (hwa.mono (by rintro x ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> assumption))
  have hle : ∀ U : Set Fˣ, Set.ncard U ≤ Fintype.card F - 1 := fun U ↦ by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_units] using
      Set.ncard_le_ncard (Set.subset_univ U) (Set.toFinite _)
  have hcard_sum : Set.ncard A + Set.ncard B + Set.ncard C ≤ 2 * (Fintype.card F - 1) := by
    by_cases hAne : A.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hAne
      have hB_le : Set.ncard B ≤ Set.ncard (A * B) :=
        (Set.ncard_image_of_injective _ (mul_right_injective a₀)).symm.trans_le
          (Set.ncard_le_ncard
            (by rintro _ ⟨b, hb, rfl⟩; exact Set.mul_mem_mul ha₀ hb) (Set.toFinite _))
      have hBC : Set.ncard (A * B) + Set.ncard C ≤ Fintype.card F - 1 :=
        (by rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]; exact hle _)
      have := hle A; omega
    · rw [Set.not_nonempty_iff_eq_empty] at hAne; rw [hAne, Set.ncard_empty]
      have := hle B; have := hle C; omega
  have hS_le : Set.ncard S ≤ Set.ncard (planarQuasiArcSet A B C) :=
    Set.ncard_le_ncard (subset_planarQuasiArcSet_preimage hS) (Set.toFinite _)
  rw [planarQuasiArcSet_def, planarSideSet_def] at hS_le
  have h1 := Set.ncard_union_le
    (((planarSidePoint12 '' A) ∪ (planarSidePoint23 '' B)) ∪ (planarSidePoint13 '' C))
    (Set.range (fundamentalPoint 2 F))
  have h2 := Set.ncard_union_le
    ((planarSidePoint12 '' A) ∪ (planarSidePoint23 '' B)) (planarSidePoint13 '' C)
  have h3 := Set.ncard_union_le (planarSidePoint12 '' A) (planarSidePoint23 '' B)
  rw [Set.ncard_image_of_injective _ injective_planarSidePoint12,
    Set.ncard_image_of_injective _ injective_planarSidePoint23] at h3
  rw [Set.ncard_image_of_injective _ injective_planarSidePoint13] at h2
  rw [Set.ncard_range_of_injective (injective_fundamentalPoint 2 F), Nat.card_fin] at h1
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; omega

end PlanarSides

/-! ### 2. Universal Upper Bound (`prop:univ`) -/
section UniversalBound

/-- **Universal Upper Bound**: $2a \le |F| - 1$ for any planar balanced quasi-arc. -/
theorem two_mul_le_card_sub_one_of_isBalancedQuasiArc_pg_two {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 2 F)} (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) a S) :
    2 * a ≤ Fintype.card F - 1 := by
  obtain ⟨A, B, hA, hB, hle⟩ := exists_isBalancedQuasiArc_pg_two_iff_mul_card.mp ⟨S, hS⟩
  by_cases ha0 : a = 0; · subst ha0; simp
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_of_ncard_ne_zero (hA ▸ ha0)
  have ha_le_AB : a ≤ Set.ncard (A * B) :=
    (hB.symm.trans (Set.ncard_image_of_injective _ (mul_right_injective a₀)).symm).trans_le
      (Set.ncard_le_ncard (by rintro _ ⟨b, hb, rfl⟩; exact Set.mul_mem_mul ha₀ hb)
        (Set.toFinite _))
  omega

/-- **Universal Upper Bound**: $a \le \lfloor (|F| - 1) / 2 \rfloor$. -/
theorem le_half_card_sub_one_of_isBalancedQuasiArc_pg_two {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 2 F)} (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) a S) :
    a ≤ (Fintype.card F - 1) / 2 := by
  have := two_mul_le_card_sub_one_of_isBalancedQuasiArc_pg_two hS; omega

end UniversalBound

/-! ### 3. Kneser's Theorem Specialization (`lem:kneser`) -/
section KneserBound

/-- **Kneser's Theorem** in finite abelian groups via the product-set stabilizer. -/
theorem kneser_mul_planar_bound {G : Type*} [CommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    let H := (A * B).mulStabilizer
    #H ≤ #(A * H) ∧ #H ≤ #(B * H) ∧ #A + #B - #H ≤ #(A * H) + #(B * H) - #H ∧
      #(A * H) + #(B * H) - #H ≤ #(A * B) ∧ (A * B) * H = A * B ∧ #H ∣ #(A * B) := by
  intro H; have hAB := hA.mul hB; have h1H := Finset.one_mem_mulStabilizer hAB
  have hX : ∀ X : Finset G, X.Nonempty → #X ≤ #(X * H) ∧ #H ≤ #(X * H) := fun X ⟨x₀, hx₀⟩ ↦
    ⟨Finset.card_le_card fun x hx ↦ Finset.mem_mul.mpr ⟨x, hx, 1, h1H, mul_one x⟩,
     (Finset.card_smul_finset x₀ H).symm ▸ Finset.card_le_card fun z hz ↦ by
       obtain ⟨h, hh, rfl⟩ := Finset.mem_smul_finset.mp hz
       exact Finset.mem_mul.mpr ⟨x₀, hx₀, h, hh, rfl⟩⟩
  exact ⟨(hX A hA).2, (hX B hB).2,
    Nat.sub_le_sub_right (Nat.add_le_add (hX A hA).1 (hX B hB).1) #H,
    Finset.kneser_mul hA hB, Finset.mul_mulStabilizer_eq_self hAB,
    Finset.card_mulStabilizer_dvd_card hAB⟩

end KneserBound

/-! ### 4. Complete Classification for Odd $q$ (`cor:odd`) -/
section OddClassification

/-- The set of squares in $F^\times$. -/
@[expose] def unitSquares (F : Type*) [Field F] : Set Fˣ := {u : Fˣ | IsSquare u}
theorem unitSquares_def (F : Type*) [Field F] : unitSquares F = {u : Fˣ | IsSquare u} := rfl
@[simp, grind =] theorem mem_unitSquares_iff {F : Type*} [Field F] {u : Fˣ} :
    u ∈ unitSquares F ↔ IsSquare u := Iff.rfl
/-- The subgroup of squares in $F^\times$. -/
@[expose] def unitSquaresSubgroup (F : Type*) [Field F] : Subgroup Fˣ where
  carrier := unitSquares F; mul_mem' ha hb := ha.mul hb; one_mem' := IsSquare.one
  inv_mem' ha := ha.inv
@[simp, grind =] theorem coe_unitSquaresSubgroup (F : Type*) [Field F] :
    (unitSquaresSubgroup F : Set Fˣ) = unitSquares F := rfl
@[simp, grind =] theorem mem_unitSquaresSubgroup_iff {F : Type*} [Field F] {u : Fˣ} :
    u ∈ unitSquaresSubgroup F ↔ IsSquare u := Iff.rfl
/-- The set of nonsquares in $F^\times$. -/
@[expose] def unitNonsquares (F : Type*) [Field F] : Set Fˣ := (unitSquares F)ᶜ
theorem unitNonsquares_def (F : Type*) [Field F] : unitNonsquares F = (unitSquares F)ᶜ := rfl
@[simp, grind =] theorem mem_unitNonsquares_iff {F : Type*} [Field F] {u : Fˣ} :
    u ∈ unitNonsquares F ↔ ¬ IsSquare u := Iff.rfl
theorem ringChar_ne_two_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : ringChar F ≠ 2 := fun h2 ↦ by
  have := FiniteField.even_card_iff_char_two.mp h2; obtain ⟨k, hk⟩ := hodd; omega
theorem three_le_card_of_odd {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : 3 ≤ Fintype.card F := by
  have := Fintype.one_lt_card (α := F); obtain ⟨k, hk⟩ := hodd; omega
private lemma sqHom_range_eq_unitSquaresSubgroup (F : Type*) [Field F] :
    (powMonoidHom 2 : Fˣ →* Fˣ).range = unitSquaresSubgroup F := by
  ext u; rw [MonoidHom.mem_range, mem_unitSquaresSubgroup_iff, IsSquare]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa [sq] using hx.symm⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, by simpa [sq] using hx.symm⟩⟩
private lemma card_sqHom_ker_of_odd {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : Nat.card (powMonoidHom 2 : Fˣ →* Fˣ).ker = 2 := by
  classical
  have hker : ((powMonoidHom 2 : Fˣ →* Fˣ).ker : Set Fˣ) = {1, -1} := by
    ext x; rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply, sq, Units.ext_iff,
      Units.val_mul, Units.val_one, mul_self_eq_one_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Units.ext_iff, Units.ext_iff, Units.val_neg, Units.val_one]
  have hne : (1 : Fˣ) ≠ -1 := fun h ↦ (Ring.neg_one_ne_one_of_char_ne_two
    (ringChar_ne_two_of_odd_card hodd)).symm (congrArg Units.val h)
  change Nat.card ↥((powMonoidHom 2 : Fˣ →* Fˣ).ker : Set Fˣ) = 2
  rw [Nat.card_coe_set_eq, hker, Set.ncard_pair hne]

/-- In a finite field $F$ of odd order $q$, $|(F^\times)^2| = (q - 1)/2$. -/
theorem ncard_unitSquares_eq_half {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : Set.ncard (unitSquares F) = (Fintype.card F - 1) / 2 := by
  classical
  have hprod := Subgroup.card_mul_index (powMonoidHom 2 : Fˣ →* Fˣ).ker
  rw [card_sqHom_ker_of_odd hodd, Subgroup.index_ker, sqHom_range_eq_unitSquaresSubgroup,
    Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units] at hprod
  change 2 * Nat.card ↥(unitSquares F) = Fintype.card F - 1 at hprod
  rw [Nat.card_coe_set_eq] at hprod; omega

/-- In a finite field $F$ of odd order $q$, $|F^\times \setminus (F^\times)^2| = (q - 1)/2$. -/
theorem ncard_unitNonsquares_eq_half {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : Set.ncard (unitNonsquares F) = (Fintype.card F - 1) / 2 := by
  classical
  have hcomp := Set.ncard_add_ncard_compl (unitSquares F)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ncard_unitSquares_eq_half hodd] at hcomp
  rw [unitNonsquares_def]; obtain ⟨k, hk⟩ := hodd; omega
private lemma smul_unitSquares_eq_of_mem {F : Type*} [Field F] {a : Fˣ}
    (ha : a ∈ unitSquares F) : a • unitSquares F = unitSquares F :=
  Set.ext fun x ↦ ⟨by rintro ⟨b, hb, rfl⟩; exact ha.mul hb,
    fun hx ↦ ⟨a⁻¹ * x, ha.inv.mul hx, mul_inv_cancel_left a x⟩⟩
private lemma smul_unitSquares_eq_of_notMem {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {a : Fˣ} (ha : a ∉ unitSquares F) :
    a • unitSquares F = unitNonsquares F := Set.eq_of_subset_of_ncard_le
  (by rintro _ ⟨b, hb, rfl⟩ hsq; exact ha (by simpa using hsq.mul hb.inv)) (by
    rw [ncard_unitNonsquares_eq_half hodd, ← Set.image_smul,
      Set.ncard_image_of_injective _ (MulAction.injective a), ncard_unitSquares_eq_half hodd])
  (Set.toFinite _)
private lemma smul_unitNonsquares_eq_of_notMem {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {a : Fˣ} (ha : a ∉ unitSquares F) :
    a • unitNonsquares F = unitSquares F := by
  have hsub : a • unitNonsquares F ⊆ unitSquares F := by
    rintro _ ⟨b, hb, rfl⟩; by_contra hns
    have hy : a • b ∈ a • unitSquares F := (smul_unitSquares_eq_of_notMem hodd ha).symm ▸ hns
    obtain ⟨s, hs, hsa⟩ := hy; exact hb (mul_left_cancel hsa ▸ hs)
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  rw [ncard_unitSquares_eq_half hodd, ← Set.image_smul,
    Set.ncard_image_of_injective _ (MulAction.injective a), ncard_unitNonsquares_eq_half hodd]
@[simp] theorem unitSquares_mul_unitSquares (F : Type*) [Field F] :
    unitSquares F * unitSquares F = unitSquares F :=
  Set.ext fun x ↦ ⟨by rintro ⟨a, ha, b, hb, rfl⟩; exact ha.mul hb,
    fun hx ↦ Set.mem_mul.mpr ⟨1, IsSquare.one, x, hx, one_mul x⟩⟩
@[simp] theorem unitSquares_mul_unitNonsquares (F : Type*) [Field F] :
    unitSquares F * unitNonsquares F = unitNonsquares F :=
  Set.ext fun x ↦ ⟨by rintro ⟨a, ha, b, hb, rfl⟩ hab; exact hb (by simpa using hab.mul ha.inv),
    fun hx ↦ Set.mem_mul.mpr ⟨1, IsSquare.one, x, hx, one_mul x⟩⟩
@[simp] theorem unitNonsquares_mul_unitSquares (F : Type*) [Field F] :
    unitNonsquares F * unitSquares F = unitNonsquares F := by
  rw [mul_comm, unitSquares_mul_unitNonsquares]
@[simp] theorem unitNonsquares_mul_unitNonsquares {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : unitNonsquares F * unitNonsquares F = unitSquares F := by
  have hne : (unitNonsquares F).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    rw [ncard_unitNonsquares_eq_half hodd]; have := three_le_card_of_odd hodd; omega)
  refine Set.ext fun x ↦ ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [← h, ← smul_unitNonsquares_eq_of_notMem hodd ha]; exact Set.smul_mem_smul_set hb
  · obtain ⟨a, ha⟩ := hne; rw [← smul_unitNonsquares_eq_of_notMem hodd ha] at hx
    obtain ⟨b, hb, rfl⟩ := hx; exact Set.mem_mul.mpr ⟨a, ha, b, hb, rfl⟩

/-- **Odd-$q$ construction 1**: $(A, B, C) = (S, S, N)$. -/
theorem isBalancedQuasiArc_unitSquares_unitNonsquares {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) :
    IsBalancedQuasiArc (fundamentalPoint 2 F) ((Fintype.card F - 1) / 2)
      (planarQuasiArcSet (unitSquares F) (unitSquares F) (unitNonsquares F)) := by
  rw [isBalancedQuasiArc_planarQuasiArcSet_iff, unitSquares_mul_unitSquares,
    ncard_unitSquares_eq_half hodd, ncard_unitNonsquares_eq_half hodd]
  exact ⟨disjoint_compl_right, rfl, rfl, rfl⟩

/-- **Odd-$q$ construction 2**: $(A, B, C) = (N, N, N)$. -/
theorem isBalancedQuasiArc_unitNonsquares {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) :
    IsBalancedQuasiArc (fundamentalPoint 2 F) ((Fintype.card F - 1) / 2)
      (planarQuasiArcSet (unitNonsquares F) (unitNonsquares F) (unitNonsquares F)) := by
  rw [isBalancedQuasiArc_planarQuasiArcSet_iff, unitNonsquares_mul_unitNonsquares hodd,
    ncard_unitNonsquares_eq_half hodd]
  exact ⟨disjoint_compl_right, rfl, rfl, rfl⟩

/-- **Complete odd-$q$ classification**: over a finite field $F$ of odd order $q$,
every balanced quasi-arc $S$ of parameter $(q - 1)/2$ equals `planarQuasiArcSet A B C` for unique
$(A, B, C)$ among `(S, S, N)`, `(S, N, S)`, `(N, S, S)`, and `(N, N, N)`. -/
theorem eq_planarQuasiArcSet_of_isBalancedQuasiArc_half {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {S : Set (PG 2 F)}
    (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) ((Fintype.card F - 1) / 2) S) :
    ∃! t : Set Fˣ × Set Fˣ × Set Fˣ, S = planarQuasiArcSet t.1 t.2.1 t.2.2 ∧
      ((t.1 = unitSquares F ∧ t.2.1 = unitSquares F ∧ t.2.2 = unitNonsquares F) ∨
        (t.1 = unitSquares F ∧ t.2.1 = unitNonsquares F ∧ t.2.2 = unitSquares F) ∨
        (t.1 = unitNonsquares F ∧ t.2.1 = unitSquares F ∧ t.2.2 = unitSquares F) ∨
        (t.1 = unitNonsquares F ∧ t.2.1 = unitNonsquares F ∧ t.2.2 = unitNonsquares F)) := by
  classical
  obtain ⟨⟨A, B, C⟩, hEq, huniq⟩ :=
    exists_unique_planarQuasiArcSet_of_subset_simplexEdges hS.2.1 hS.2.2.1
  have hS' := hS; rw [hEq, isBalancedQuasiArc_planarQuasiArcSet_iff] at hS'
  rcases hS' with ⟨hdisj, hA, hB, hC⟩
  let A' := (Set.toFinite A).toFinset; let B' := (Set.toFinite B).toFinset
  let C' := (Set.toFinite C).toFinset; have h3 := three_le_card_of_odd hodd
  have hA_card : #A' = (Fintype.card F - 1) / 2 := (by simpa [A', ← Set.ncard_coe_finset] using hA)
  have hB_card : #B' = (Fintype.card F - 1) / 2 := (by simpa [B', ← Set.ncard_coe_finset] using hB)
  have hC_card : #C' = (Fintype.card F - 1) / 2 := (by simpa [C', ← Set.ncard_coe_finset] using hC)
  have hAne : A'.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B'.Nonempty := Finset.card_pos.mp (by omega); have hABne := hAne.mul hBne
  have hdisj' : Disjoint (A' * B') C' :=
    (by rw [← Finset.disjoint_coe, Finset.coe_mul]; simpa [A', B', C'] using hdisj)
  have hAB_le_half : #(A' * B') ≤ (Fintype.card F - 1) / 2 := by
    have hu := Finset.card_le_univ ((A' * B') ∪ C')
    rw [Finset.card_union_of_disjoint hdisj', Fintype.card_units, hC_card] at hu
    obtain ⟨k, hk⟩ := hodd; omega
  let H := (A' * B').mulStabilizer
  have hkneser := Finset.card_add_card_le_card_mul_add_card_stabilizer hAne hBne
  change #A' + #B' ≤ #(A' * B') + #H at hkneser
  have hH_ge : (Fintype.card F - 1) / 2 ≤ #H := (by obtain ⟨k, hk⟩ := hodd; omega)
  have hH_le : #H ≤ #(A' * B') :=
    Nat.le_of_dvd hABne.card_pos (Finset.card_mulStabilizer_dvd_card hABne)
  have hH_eq : #H = (Fintype.card F - 1) / 2 := (by omega)
  have hAB_eq : #(A' * B') = (Fintype.card F - 1) / 2 := (by omega)
  have hK_eq : MulAction.stabilizer Fˣ (A' * B') = unitSquaresSubgroup F := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [← Finset.card_mulStabilizer_eq_natCard hABne,
      show #(A' * B').mulStabilizer = #H from rfl, hH_eq]
    change _ = Nat.card ↥(unitSquares F); rw [Nat.card_coe_set_eq, ncard_unitSquares_eq_half hodd]
  have hH_coe : (H : Set Fˣ) = unitSquares F :=
    (by rw [Finset.coe_mulStabilizer hABne, hK_eq, coe_unitSquaresSubgroup])
  have ⟨t, ht⟩ := hABne
  have hAB_eq_coset : A' * B' = t • H := (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_smul_finset.mp hz
    rw [← Finset.mul_mulStabilizer_eq_self hABne]; exact Finset.mem_mul.mpr ⟨t, ht, h, hh, rfl⟩)
    (by rw [Finset.card_smul_finset, hH_eq, hAB_eq])).symm
  have hcoset_of_mul : ∀ (X Y : Finset Fˣ) (y₀ : Fˣ), #X = (Fintype.card F - 1) / 2 →
      y₀ ∈ Y → X * Y = t • H → X = (t * y₀⁻¹) • H := fun X Y y₀ hX hy₀ hXY ↦
    Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      obtain ⟨h, hh, hheq⟩ := Finset.mem_smul_finset.mp
        (hXY ▸ Finset.mem_mul.mpr ⟨x, hx, y₀, hy₀, rfl⟩)
      exact Finset.mem_smul_finset.mpr ⟨h, hh, by
        simp only [smul_eq_mul] at hheq ⊢; rw [mul_right_comm, hheq, mul_inv_cancel_right]⟩)
      (by rw [Finset.card_smul_finset, hH_eq, hX])
  obtain ⟨b₀, hb₀⟩ := hBne; obtain ⟨a₀, ha₀⟩ := hAne
  have hA_eq_coset := hcoset_of_mul A' B' b₀ hA_card hb₀ hAB_eq_coset
  have hB_eq_coset := hcoset_of_mul B' A' a₀ hB_card ha₀ (mul_comm B' A' ▸ hAB_eq_coset)
  have hcoset_dich : ∀ u : Fˣ, u • unitSquares F = unitSquares F ∨
      u • unitSquares F = unitNonsquares F := fun u ↦ if hu : u ∈ unitSquares F then
    Or.inl (smul_unitSquares_eq_of_mem hu) else Or.inr (smul_unitSquares_eq_of_notMem hodd hu)
  have hA_dich := hcoset_dich (t * b₀⁻¹); have hB_dich := hcoset_dich (t * a₀⁻¹)
  rw [show (t * b₀⁻¹) • unitSquares F = A from
    (by rw [← hH_coe, ← Finset.coe_smul_finset, ← hA_eq_coset]; simp [A'])] at hA_dich
  rw [show (t * a₀⁻¹) • unitSquares F = B from
    (by rw [← hH_coe, ← Finset.coe_smul_finset, ← hB_eq_coset]; simp [B'])] at hB_dich
  have hC_eq_compl : ∀ {U : Set Fˣ}, A * B = U → Set.ncard U = (Fintype.card F - 1) / 2 →
      C = Uᶜ := fun {U} hABU hUcard ↦ Set.eq_of_subset_of_ncard_le
    (hABU ▸ Set.disjoint_right.mp hdisj) (by
      have hcomp := Set.ncard_add_ncard_compl U
      rw [Nat.card_eq_fintype_card, Fintype.card_units, hUcard] at hcomp; rw [hC]
      obtain ⟨k, hk⟩ := hodd; omega) (Set.toFinite _)
  have hcases : (A = unitSquares F ∧ B = unitSquares F ∧ C = unitNonsquares F) ∨
      (A = unitSquares F ∧ B = unitNonsquares F ∧ C = unitSquares F) ∨
      (A = unitNonsquares F ∧ B = unitSquares F ∧ C = unitSquares F) ∨
      (A = unitNonsquares F ∧ B = unitNonsquares F ∧ C = unitNonsquares F) := by
    rcases hA_dich with hAS | hAN <;> rcases hB_dich with hBS | hBN
    · exact Or.inl ⟨hAS, hBS, hC_eq_compl (by rw [hAS, hBS, unitSquares_mul_unitSquares])
        (ncard_unitSquares_eq_half hodd)⟩
    · refine Or.inr (Or.inl ⟨hAS, hBN, ?_⟩); have h := hC_eq_compl
        (by rw [hAS, hBN, unitSquares_mul_unitNonsquares]) (ncard_unitNonsquares_eq_half hodd)
      rwa [unitNonsquares_def, compl_compl] at h
    · refine Or.inr (Or.inr (Or.inl ⟨hAN, hBS, ?_⟩)); have h := hC_eq_compl
        (by rw [hAN, hBS, unitNonsquares_mul_unitSquares]) (ncard_unitNonsquares_eq_half hodd)
      rwa [unitNonsquares_def, compl_compl] at h
    · exact Or.inr (Or.inr (Or.inr ⟨hAN, hBN, hC_eq_compl
        (by rw [hAN, hBN, unitNonsquares_mul_unitNonsquares hodd])
        (ncard_unitSquares_eq_half hodd)⟩))
  exact ⟨(A, B, C), ⟨hEq, hcases⟩, fun t' ⟨ht'Eq, _⟩ ↦ huniq t' ht'Eq⟩
private def swap01Equiv (F : Type*) [Field F] : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) where
  toFun x := ![x 1, x 0, x 2]; invFun x := ![x 1, x 0, x 2]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl
private def cycleNegEquiv (F : Type*) [Field F] : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) where
  toFun x := ![-x 1, x 2, x 0]; invFun x := ![x 2, -x 0, x 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
private lemma mapEquiv_mk_eq {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    {u v : Fin 3 → F} (hu : u ≠ 0) (hv : v ≠ 0) (t : F) (ht : ∀ k, t * v k = (e u) k) :
    Projectivization.mapEquiv e (Projectivization.mk F u hu) = Projectivization.mk F v hv := by
  rw [Projectivization.mapEquiv_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨t, funext ht⟩
private lemma mapEquiv_swap01_fundamentalPoint {F : Type*} [Field F] (i : Fin 3) :
    Projectivization.mapEquiv (swap01Equiv F) (fundamentalPoint 2 F i) =
      fundamentalPoint 2 F (Equiv.swap 0 1 i) :=
  mapEquiv_mk_eq _ _ _ 1 fun k ↦ by
    fin_cases i <;> fin_cases k <;> simp [swap01Equiv, Equiv.swap_apply_def]
private lemma mapEquiv_cycleNeg_fundamentalPoint {F : Type*} [Field F] (i : Fin 3) :
    Projectivization.mapEquiv (cycleNegEquiv F) (fundamentalPoint 2 F i) =
      fundamentalPoint 2 F (i + 2) := by
  fin_cases i <;> [exact mapEquiv_mk_eq _ _ _ 1 (fun k ↦ by fin_cases k <;> simp [cycleNegEquiv]);
    exact mapEquiv_mk_eq _ _ _ (-1) (fun k ↦ by fin_cases k <;> simp [cycleNegEquiv]);
    exact mapEquiv_mk_eq _ _ _ 1 (fun k ↦ by fin_cases k <;> simp [cycleNegEquiv])]
private lemma image_mapEquiv_range_fundamentalPoint {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) {σ : Equiv.Perm (Fin 3)}
    (h : ∀ i, Projectivization.mapEquiv e (fundamentalPoint 2 F i) = fundamentalPoint 2 F (σ i)) :
    Projectivization.mapEquiv e '' Set.range (fundamentalPoint 2 F) =
      Set.range (fundamentalPoint 2 F) := by
  rw [← Set.range_comp, show Projectivization.mapEquiv e ∘ fundamentalPoint 2 F =
    fundamentalPoint 2 F ∘ σ from funext h, Set.range_comp, σ.range_eq_univ, Set.image_univ]
private lemma mapEquiv_swap01_planarQuasiArcSet {F : Type*} [Field F] (A B C : Set Fˣ) :
    Projectivization.mapEquiv (swap01Equiv F) '' planarQuasiArcSet A B C =
      planarQuasiArcSet (Inv.inv '' A) C B := by
  have h12 : Projectivization.mapEquiv (swap01Equiv F) ∘ planarSidePoint12 =
      planarSidePoint12 ∘ Inv.inv := funext fun a ↦ mapEquiv_mk_eq _ _ _ (-(a : F)) fun k ↦ by
    fin_cases k <;> simp [swap01Equiv, Units.val_inv_eq_inv_val]
  have h23 : Projectivization.mapEquiv (swap01Equiv F) ∘ planarSidePoint23 = planarSidePoint13 :=
    funext fun b ↦ mapEquiv_mk_eq _ _ _ 1 fun k ↦ by fin_cases k <;> simp [swap01Equiv]
  have h13 : Projectivization.mapEquiv (swap01Equiv F) ∘ planarSidePoint13 = planarSidePoint23 :=
    funext fun c ↦ mapEquiv_mk_eq _ _ _ 1 fun k ↦ by fin_cases k <;> simp [swap01Equiv]
  rw [planarQuasiArcSet_def, planarSideSet_def, Set.image_union, Set.image_union, Set.image_union,
    ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, h12, h23, h13, Set.image_comp,
    image_mapEquiv_range_fundamentalPoint _ mapEquiv_swap01_fundamentalPoint,
    planarQuasiArcSet_def, planarSideSet_def]
  ext z; simp only [Set.mem_union]; tauto
private lemma mapEquiv_cycleNeg_planarQuasiArcSet {F : Type*} [Field F] (A B C : Set Fˣ) :
    Projectivization.mapEquiv (cycleNegEquiv F) '' planarQuasiArcSet A B C =
      planarQuasiArcSet B (Inv.inv '' C) (Inv.inv '' A) := by
  have h12 : Projectivization.mapEquiv (cycleNegEquiv F) ∘ planarSidePoint12 =
      planarSidePoint13 ∘ Inv.inv := funext fun a ↦ mapEquiv_mk_eq _ _ _ (a : F) fun k ↦ by
    fin_cases k <;> simp [cycleNegEquiv, Units.val_inv_eq_inv_val]
  have h23 : Projectivization.mapEquiv (cycleNegEquiv F) ∘ planarSidePoint23 = planarSidePoint12 :=
    funext fun b ↦ mapEquiv_mk_eq _ _ _ (-1) fun k ↦ by fin_cases k <;> simp [cycleNegEquiv]
  have h13 : Projectivization.mapEquiv (cycleNegEquiv F) ∘ planarSidePoint13 =
      planarSidePoint23 ∘ Inv.inv := funext fun c ↦ mapEquiv_mk_eq _ _ _ (c : F) fun k ↦ by
    fin_cases k <;> simp [cycleNegEquiv, Units.val_inv_eq_inv_val]
  let σ : Equiv.Perm (Fin 3) := ⟨(· + 2), (· + 1), fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> decide⟩
  rw [planarQuasiArcSet_def, planarSideSet_def, Set.image_union, Set.image_union, Set.image_union,
    ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, h12, h23, h13,
    Set.image_comp planarSidePoint13, Set.image_comp planarSidePoint23,
    image_mapEquiv_range_fundamentalPoint _ (σ := σ) mapEquiv_cycleNeg_fundamentalPoint,
    planarQuasiArcSet_def, planarSideSet_def]
  ext z; simp only [Set.mem_union]; tauto

/-- **Projective equivalence form of the odd-$q$ classification**. -/
theorem exists_linearEquiv_image_eq_of_isBalancedQuasiArc_half {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {S : Set (PG 2 F)}
    (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) ((Fintype.card F - 1) / 2) S) :
    ∃ (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (σ : Equiv.Perm (Fin 3)),
      (∀ i, Projectivization.mapEquiv e (fundamentalPoint 2 F i) =
        fundamentalPoint 2 F (σ i)) ∧
      (Projectivization.mapEquiv e '' S =
          planarQuasiArcSet (unitSquares F) (unitSquares F) (unitNonsquares F) ∨
        Projectivization.mapEquiv e '' S =
          planarQuasiArcSet (unitNonsquares F) (unitNonsquares F) (unitNonsquares F)) := by
  have hinvS : Inv.inv '' unitSquares F = unitSquares F :=
    Set.ext fun x ↦ ⟨by rintro ⟨y, hy, rfl⟩; exact hy.inv, fun hx ↦ ⟨x⁻¹, hx.inv, inv_inv x⟩⟩
  have hinvN : Inv.inv '' unitNonsquares F = unitNonsquares F :=
    Set.ext fun x ↦ ⟨by rintro ⟨y, hy, rfl⟩ hsq; exact hy (by simpa using hsq.inv),
      fun hx ↦ ⟨x⁻¹, fun hsq ↦ hx (by simpa using hsq.inv), inv_inv x⟩⟩
  obtain ⟨⟨A, B, C⟩, ⟨hEq, hcases⟩, _⟩ := eq_planarQuasiArcSet_of_isBalancedQuasiArc_half hodd hS
  rw [hEq]; rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨LinearEquiv.refl F _, Equiv.refl _, fun _ ↦ by simp, Or.inl (by simp)⟩
  · exact ⟨swap01Equiv F, Equiv.swap 0 1, mapEquiv_swap01_fundamentalPoint,
      Or.inl (by rw [mapEquiv_swap01_planarQuasiArcSet, hinvS])⟩
  · exact ⟨cycleNegEquiv F, ⟨(· + 2), (· + 1), fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩, mapEquiv_cycleNeg_fundamentalPoint,
      Or.inl (by rw [mapEquiv_cycleNeg_planarQuasiArcSet, hinvS, hinvN])⟩
  · exact ⟨LinearEquiv.refl F _, Equiv.refl _, fun _ ↦ by simp, Or.inr (by simp)⟩
end OddClassification

/-! ### 5. Minimum Product Set Size in Finite Cyclic Groups (`lem:minprod`) -/
section MinProdCyclic
/-- The minimum product-set bound $\min_{d \mid n} d(2\lceil a/d \rceil - 1)$ for $n \ge 1$. -/
@[expose] def cyclicMinProdBound (n a : ℕ) : ℕ := if h : n = 0 then 0 else
    (Nat.divisors n).inf' (Nat.nonempty_divisors.mpr h) (fun d ↦ d * (2 * ((a + d - 1) / d) - 1))
theorem cyclicMinProdBound_def (n a : ℕ) :
    cyclicMinProdBound n a = if h : n = 0 then 0 else
      (Nat.divisors n).inf' (Nat.nonempty_divisors.mpr h)
        (fun d ↦ d * (2 * ((a + d - 1) / d) - 1)) := rfl
private lemma rat_div_bounds {a d : ℕ} (ha : a ≠ 0) (hd : 1 ≤ d) :
    ((((a + d - 1) / d - 1 : ℕ) : ℚ)) < (a : ℚ) / (d : ℚ) ∧
      (a : ℚ) / (d : ℚ) ≤ (((a + d - 1) / d : ℕ) : ℚ) := by
  set q := (a + d - 1) / d; have hdm : d * q + (a + d - 1) % d = a + d - 1 := Nat.div_add_mod _ _
  have hmod : (a + d - 1) % d < d := Nat.mod_lt _ (by omega)
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hsub : (q - 1) * d + d = d * q := (by rw [← add_one_mul, Nat.sub_add_cancel hq1, mul_comm])
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by exact_mod_cast (by omega : (q - 1) * d < a)),
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast (by rw [mul_comm q d]; omega : a ≤ q * d))⟩

/-- `Nat.ceil` variant of `ceil_div_eq`: `⌈(a : ℚ) / d⌉₊ = (a + d - 1) / d`. -/
theorem natCeil_div_eq {a d : ℕ} (hd : 1 ≤ d) : Nat.ceil ((a : ℚ) / (d : ℚ)) = (a + d - 1) / d := by
  by_cases ha : a = 0
  · subst ha; rw [show (0 + d - 1) / d = 0 from Nat.div_eq_of_lt (by omega),
      Nat.cast_zero, zero_div, Nat.ceil_zero]
  · have hq1 : 1 ≤ (a + d - 1) / d := Nat.div_pos (by omega) (by omega)
    obtain ⟨hlt, hle⟩ := rat_div_bounds ha hd
    exact (Nat.ceil_eq_iff (by positivity)).mpr ⟨by simpa [Nat.cast_sub hq1] using hlt, hle⟩

/-- Bridge lemma connecting `((a : ℚ) / (d : ℚ)).ceil.toNat` to `(a + d - 1) / d`. -/
theorem ceil_div_eq {a d : ℕ} (hd : 1 ≤ d) : ((a : ℚ) / (d : ℚ)).ceil.toNat = (a + d - 1) / d := by
  rw [← natCeil_div_eq hd, ← Int.ceil_toNat, show ((a : ℚ) / d).ceil = ⌈(a : ℚ) / d⌉ from
    le_antisymm (Rat.ceil_le_iff.mpr (Int.le_ceil _))
      (Int.ceil_le.mpr (not_lt.mp fun h ↦ by linarith [Rat.lt_ceil_iff.mpr h]))]
private lemma ceil_nat_le_iff_le_mul {a d k : ℕ} (hd : 1 ≤ d) :
    (a + d - 1) / d ≤ k ↔ a ≤ k * d := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]; omega
private lemma mul_pred_ceil_lt_of_pos {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) :
    d * ((a + d - 1) / d - 1) < a := by
  set q := (a + d - 1) / d; have hq : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hdm : d * q + (a + d - 1) % d = a + d - 1 := Nat.div_add_mod _ _
  have hmod : (a + d - 1) % d < d := Nat.mod_lt _ (by omega)
  have hsub : d * (q - 1) + d = d * q := (by rw [← mul_add_one, Nat.sub_add_cancel hq]); omega
private lemma le_mul_ceil {a d : ℕ} (hd : 1 ≤ d) : a ≤ d * ((a + d - 1) / d) := by
  have := (ceil_nat_le_iff_le_mul (a := a) (d := d) (k := (a + d - 1) / d) hd).mp le_rfl; linarith
private lemma card_zpowers_div_eq {G : Type*} [CommGroup G] [Fintype G] {g : G}
    (hg : Subgroup.zpowers g = ⊤) {d : ℕ} (hd : d ∣ Fintype.card G) :
    Nat.card (Subgroup.zpowers (g ^ (Fintype.card G / d))) = d := by
  have hNd : Fintype.card G / d * d = Fintype.card G := Nat.div_mul_cancel hd
  have hN_pos : 0 < Fintype.card G / d := (by have := Fintype.card_pos (α := G); nlinarith)
  rw [Nat.card_zpowers, orderOf_pow g, orderOf_eq_card_of_zpowers_eq_top hg,
    Nat.card_eq_fintype_card, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd)]
  exact Nat.div_eq_of_eq_mul_left hN_pos (mul_comm _ d ▸ hNd.symm)
private lemma finset_card_of_subgroup {G : Type*} [Group G] {H : Subgroup G} {d : ℕ}
    (hH : Nat.card H = d) {Hfin : Finset G} (hmem : ∀ x, x ∈ Hfin ↔ x ∈ H) : #Hfin = d := by
  rw [← Fintype.card_coe Hfin, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.subtypeEquivRight hmem)).trans hH
private lemma coset_union_construction {G : Type*} [CommGroup G] [IsCyclic G] [Fintype G]
    [DecidableEq G] {g : G} (hg : Subgroup.zpowers g = ⊤) {d m a : ℕ}
    (hd : d ∣ Fintype.card G) (hd1 : 1 ≤ d) (hm1 : 1 ≤ m)
    (ha_lo : d * (m - 1) < a) (hmN : 2 * m - 1 ≤ Fintype.card G / d)
    {H : Subgroup G} (hH : Nat.card H = d) (Hfin : Finset G) (hHfin_mem : ∀ x, x ∈ Hfin ↔ x ∈ H)
    {R : Finset G} (hRsub : R ⊆ (g ^ (m - 1)) • Hfin) (hRcard : #R = a - (m - 1) * d) :
    let A : Finset G := ((Finset.range (m - 1)).biUnion fun i ↦ (g ^ i) • Hfin) ∪ R
    #A = a ∧ #(A * A) ≤ d * (2 * m - 1) ∧
      (a = d * m → R = (g ^ (m - 1)) • Hfin ∧ #(A * A) = d * (2 * m - 1)) := by
  classical
  set n := Fintype.card G; set N := n / d; have hNd : N * d = n := Nat.div_mul_cancel hd
  have hH_index : H.index = N := by
    have hmul := H.card_mul_index; rw [hH, Nat.card_eq_fintype_card] at hmul
    change d * H.index = n at hmul; nlinarith
  let π := QuotientGroup.mk' H; let q : G ⧸ H := π g
  have hord_q : orderOf q = N := by
    have hgen_q : Subgroup.zpowers q = ⊤ := by
      rw [← MonoidHom.map_zpowers, hg, ← MonoidHom.range_eq_map]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective H)
    rw [orderOf_eq_card_of_zpowers_eq_top hgen_q, ← H.index_eq_card, hH_index]
  have hq_inj : ∀ i j : ℕ, i < N → j < N → q ^ i = q ^ j → i = j := fun i j hi hj hij ↦ by
    have hlt : ∀ u v : ℕ, u < v → v < N → q ^ u = q ^ v → False := fun u v huv hvN hq ↦ by
      have h1 : q ^ (v - u) = 1 := mul_left_cancel (a := q ^ u)
        (by rw [← pow_add, show u + (v - u) = v by omega, hq, mul_one])
      have := Nat.le_of_dvd (by omega) (hord_q ▸ orderOf_dvd_of_pow_eq_one h1); omega
    rcases lt_trichotomy i j with h | rfl | h <;> [exact absurd hij (hlt i j h hj); rfl;
      exact absurd hij.symm (hlt j i h hi)]
  have hπ_smul : ∀ (t : ℕ) {h : G}, h ∈ Hfin → π (g ^ t * h) = q ^ t := fun t h hh ↦ by
    simp [π, q, (QuotientGroup.eq_one_iff h).mpr ((hHfin_mem h).mp hh)]
  have hHfin_card : #Hfin = d := finset_card_of_subgroup hH hHfin_mem
  have hcoset_disj : ∀ i j : ℕ, i < N → j < N → i ≠ j →
      Disjoint ((g ^ i) • Hfin) ((g ^ j) • Hfin) := fun i j hi hj hne ↦
    Finset.disjoint_left.mpr fun x hxi hxj ↦ by
      obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_smul_finset.mp hxi
      obtain ⟨h₂, hh₂, hxeq⟩ := Finset.mem_smul_finset.mp hxj
      exact hne (hq_inj i j hi hj (by
        simpa [smul_eq_mul, hπ_smul _ hh₁, hπ_smul _ hh₂] using congrArg π hxeq.symm))
  let P : Finset G := (Finset.range (m - 1)).biUnion fun i ↦ (g ^ i) • Hfin
  let A : Finset G := P ∪ R
  have hP_card : #P = (m - 1) * d := by
    rw [Finset.card_biUnion fun i hi j hj hij ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact hcoset_disj i j (by omega) (by omega) hij]
    simp [Finset.card_smul_finset, hHfin_card]
  have hPR_disj : Disjoint P R := Finset.disjoint_left.mpr fun x hxP hxR ↦ by
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxP; rw [Finset.mem_range] at hi
    exact Finset.disjoint_left.mp (hcoset_disj i (m - 1) (by omega) (by omega) (by omega))
      hxi (hRsub hxR)
  have hA_card : #A = a := by
    rw [Finset.card_union_of_disjoint hPR_disj, hP_card, hRcard]
    have : (m - 1) * d ≤ a := (by linarith); omega
  have hA_im : A.image π ⊆ (Finset.range m).image (fun i ↦ q ^ i) := fun y hy ↦ by
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy; rcases Finset.mem_union.mp hxA with hxP | hxR
    · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxP; rw [Finset.mem_range] at hi
      obtain ⟨h, hh, rfl⟩ := Finset.mem_smul_finset.mp hxi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), (hπ_smul i hh).symm⟩
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_smul_finset.mp (hRsub hxR)
      exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), (hπ_smul (m - 1) hh).symm⟩
  have hAA_im : (A * A).image π ⊆ (Finset.range (2 * m - 1)).image (fun k ↦ q ^ k) := fun z hz ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hw
    obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp (hA_im (Finset.mem_image_of_mem π hx))
    obtain ⟨j, hj, hpj⟩ := Finset.mem_image.mp (hA_im (Finset.mem_image_of_mem π hy))
    rw [Finset.mem_range] at hi hj; exact Finset.mem_image.mpr
      ⟨i + j, Finset.mem_range.mpr (by omega), by rw [map_mul, ← hpi, ← hpj, pow_add]⟩
  have hAA_le : #(A * A) ≤ d * (2 * m - 1) := by
    have him_le : #((A * A).image π) ≤ 2 * m - 1 :=
      (Finset.card_le_card hAA_im).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
    have h1 : #(A * A) ≤ #((A * A) * Hfin) := Finset.card_le_card fun z hz ↦
      Finset.mem_mul.mpr ⟨z, hz, 1, (hHfin_mem 1).mpr H.one_mem, mul_one z⟩
    rw [Finset.card_mul_subgroup_eq_card_image_mul_card H hHfin_mem _, hHfin_card] at h1
    exact h1.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left d him_le)
  refine ⟨hA_card, hAA_le, fun ha_eq ↦ ?_⟩
  have hR_eq_full : R = (g ^ (m - 1)) • Hfin := Finset.eq_of_subset_of_card_le hRsub (by
    have : d * m = (m - 1) * d + d := (by rw [mul_comm d m, ← add_one_mul, Nat.sub_add_cancel hm1])
    rw [hRcard, Finset.card_smul_finset, hHfin_card, ha_eq]; omega)
  have hAA_eq_biUnion : A * A = (Finset.range (2 * m - 1)).biUnion fun k ↦ (g ^ k) • Hfin := by
    ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨k, hk, hqk⟩ := Finset.mem_image.mp (hAA_im (Finset.mem_image_of_mem π hz))
      refine Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_smul_finset.mpr
        ⟨(g ^ k)⁻¹ * z, ?_, mul_inv_cancel_left (g ^ k) z⟩⟩
      rw [hHfin_mem, ← QuotientGroup.eq_one_iff]; change π ((g ^ k)⁻¹ * z) = 1
      rw [map_mul, map_inv, map_pow, show π z = q ^ k from hqk.symm, inv_mul_cancel]
    · obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp hz; rw [Finset.mem_range] at hk
      obtain ⟨h, hh, rfl⟩ := Finset.mem_smul_finset.mp hzk
      obtain ⟨i, j, hi, hj, hij⟩ : ∃ i j, i < m ∧ j < m ∧ i + j = k :=
        if hkm : k < m then ⟨k, 0, hkm, hm1, add_zero k⟩
        else ⟨m - 1, k - (m - 1), by omega, by omega, by omega⟩
      have hmemA : ∀ t < m, ∀ x ∈ Hfin, g ^ t * x ∈ A := fun t ht x hx ↦
        if htm : t < m - 1 then Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_range.mpr htm, Finset.mem_smul_finset.mpr ⟨x, hx, rfl⟩⟩)
        else Finset.mem_union_right _ ((show t = m - 1 by omega) ▸ hR_eq_full ▸
          Finset.mem_smul_finset.mpr ⟨x, hx, rfl⟩)
      exact Finset.mem_mul.mpr ⟨g ^ i, by simpa using hmemA i hi 1 ((hHfin_mem 1).mpr H.one_mem),
        g ^ j * h, hmemA j hj h hh, by simp [smul_eq_mul, ← mul_assoc, ← pow_add, hij]⟩
  exact ⟨hR_eq_full, by
    rw [hAA_eq_biUnion, Finset.card_biUnion fun i hi j hj hij ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hi hj; exact hcoset_disj i j (by omega)
        (by omega) hij]
    simp [Finset.card_smul_finset, hHfin_card, mul_comm]⟩

/-- Lower bound for minimum product-set size in finite cyclic groups. -/
theorem cyclicMinProdBound_le_card_mul {G : Type*} [CommGroup G] [IsCyclic G] [Fintype G]
    [DecidableEq G] {a : ℕ} (ha1 : 1 ≤ a) {A B : Finset G} (hA : #A = a) (hB : #B = a) :
    cyclicMinProdBound (Fintype.card G) a ≤ #(A * B) := by
  classical
  have hn_pos : Fintype.card G ≠ 0 := (Fintype.card_pos (α := G)).ne'
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  let H := (A * B).mulStabilizer; let d := #H
  have hd_pos : 1 ≤ d := (Finset.mulStabilizer_nonempty (hAne.mul hBne)).card_pos
  have hd_dvd : d ∣ Fintype.card G := (by
    dsimp [d, H]
    rw [Finset.card_mulStabilizer_eq_natCard (hAne.mul hBne), ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card _)
  let K : Subgroup G := MulAction.stabilizer G (A * B); let m := (a + d - 1) / d
  have hmemK : ∀ g, g ∈ H ↔ g ∈ K := fun _ ↦
    Finset.mem_mulStabilizer_iff_mem_stabilizer (hAne.mul hBne)
  have h1H := Finset.one_mem_mulStabilizer (hAne.mul hBne)
  have hX_ge : ∀ X : Finset G, #X = a → d * m ≤ #(X * H) := fun X hX ↦ by
    have hcard := Finset.card_mul_subgroup_eq_card_image_mul_card K hmemK X
    change #(X * H) = #(X.image (QuotientGroup.mk' K)) * d at hcard
    have hX_le : a ≤ #(X * H) := hX ▸ Finset.card_le_card fun x hx ↦
      Finset.mem_mul.mpr ⟨x, hx, 1, h1H, mul_one x⟩
    rw [hcard] at hX_le ⊢; rw [mul_comm]
    exact Nat.mul_le_mul_right d ((ceil_nat_le_iff_le_mul hd_pos).mpr hX_le)
  have hAH_ge := hX_ge A hA; have hBH_ge := hX_ge B hB
  have hkneser := Finset.card_mul_stabilizer_add_le hAne hBne
  change #(A * H) + #(B * H) ≤ #(A * B) + d at hkneser
  have hm1 : 1 ≤ m := Nat.div_pos (by omega) hd_pos
  have hd_bound : d * (2 * m - 1) ≤ #(A * B) := by
    have h2 : d * (2 * m - 1) + d = d * m + d * m :=
      (by rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), two_mul, mul_add])
    omega
  rw [cyclicMinProdBound_def]; split_ifs with hn0
  · exact absurd hn0 hn_pos
  · exact (Finset.inf'_le (fun d' ↦ d' * (2 * ((a + d' - 1) / d') - 1))
      (Nat.mem_divisors.mpr ⟨hd_dvd, hn_pos⟩)).trans hd_bound

/-- Attainment of the minimum product-set bound in finite cyclic groups. -/
theorem exists_card_mul_eq_cyclicMinProdBound {G : Type*} [CommGroup G] [IsCyclic G] [Fintype G]
    [DecidableEq G] {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ Fintype.card G) :
    ∃ A B : Finset G, #A = a ∧ #B = a ∧ #(A * B) = cyclicMinProdBound (Fintype.card G) a := by
  have hn_pos : Fintype.card G ≠ 0 := (Fintype.card_pos (α := G)).ne'
  have hbound_le_n : cyclicMinProdBound (Fintype.card G) a ≤ Fintype.card G := by
    rw [cyclicMinProdBound_def]; split_ifs with hn0
    · exact absurd hn0 hn_pos
    · have hle := Finset.inf'_le (fun d' ↦ d' * (2 * ((a + d' - 1) / d') - 1))
        (Nat.mem_divisors.mpr ⟨dvd_rfl, hn_pos⟩)
      have hq : (a + Fintype.card G - 1) / Fintype.card G = 1 := Nat.le_antisymm
        (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul Fintype.card_pos).mpr (by omega)))
        (Nat.div_pos (by omega) Fintype.card_pos)
      rw [hq] at hle; exact hle.trans (by simp)
  rw [cyclicMinProdBound_def] at hbound_le_n ⊢; split_ifs at hbound_le_n ⊢ with hn0
  · exact absurd hn0 hn_pos
  · obtain ⟨d, hd_mem, hd_eq⟩ := Finset.exists_mem_eq_inf'
      (Nat.nonempty_divisors.mpr hn_pos) (fun d' ↦ d' * (2 * ((a + d' - 1) / d') - 1))
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd_mem
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd Fintype.card_pos
    set m := (a + d - 1) / d; have hm1 : 1 ≤ m := Nat.div_pos (by omega) hd1
    have hmN : 2 * m - 1 ≤ Fintype.card G / d := by
      have heq : d * (2 * m - 1) ≤ Fintype.card G := (by rw [← hd_eq]; exact hbound_le_n)
      rw [← Nat.div_mul_cancel hd_dvd, mul_comm (Fintype.card G / d) d] at heq
      exact Nat.le_of_mul_le_mul_left heq hd1
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
    let H : Subgroup G := Subgroup.zpowers (g ^ (Fintype.card G / d))
    let Hfin : Finset G := Finset.univ.filter (· ∈ H)
    have hH_card : Nat.card H = d := card_zpowers_div_eq hg hd_dvd
    have hHfin_mem : ∀ x, x ∈ Hfin ↔ x ∈ H := fun x ↦ by simp [Hfin]
    have hHfin_card : #Hfin = d := finset_card_of_subgroup hH_card hHfin_mem
    have ha_lo : d * (m - 1) < a := mul_pred_ceil_lt_of_pos ha1 hd1
    have ha_hi : a ≤ d * m := le_mul_ceil (a := a) hd1
    have hdm_eq : d * m = (m - 1) * d + d :=
      (by rw [mul_comm d m, ← add_one_mul, Nat.sub_add_cancel hm1])
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq (by
      rw [Finset.card_smul_finset, hHfin_card]; omega : a - (m - 1) * d ≤ #((g ^ (m - 1)) • Hfin))
    obtain ⟨hA_card, hAA_le, _⟩ := coset_union_construction hg hd_dvd hd1 hm1 ha_lo hmN
      hH_card Hfin hHfin_mem hRsub hRcard
    refine ⟨_, _, hA_card, hA_card, ?_⟩
    have hlow := cyclicMinProdBound_le_card_mul ha1 hA_card hA_card
    rw [cyclicMinProdBound_def] at hlow; split_ifs at hlow; rw [hd_eq] at hlow; rw [hd_eq]; omega

/-- **Minimum product-set size in finite cyclic groups**. -/
theorem min_card_mul_eq_cyclicMinProdBound {G : Type*} [CommGroup G] [IsCyclic G] [Fintype G]
    [DecidableEq G] {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ Fintype.card G) :
    IsLeast {k : ℕ | ∃ A B : Finset G, #A = a ∧ #B = a ∧ #(A * B) = k}
      (cyclicMinProdBound (Fintype.card G) a) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_card_mul_eq_cyclicMinProdBound (G := G) ha1 han
  exact ⟨⟨A, B, hA, hB, hAB⟩, fun _ ⟨_, _, hA', hB', h⟩ ↦
    h ▸ cyclicMinProdBound_le_card_mul ha1 hA' hB'⟩

end MinProdCyclic

/-! ### 6. Maximum Parameter in $\mathrm{PG}(2, q)$, Explicit Coset Construction, and Benchmarks -/
section MainPlanarTheorem

/-- Admissible pairs $(d, m)$ with $d \mid n$, $m \ge 1$, and $d(3m - 2) < n$. -/
@[expose] def admissibleDivCosetPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Nat.divisors n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 * (3 * p.2 - 2) < n)
theorem admissibleDivCosetPairs_def (n : ℕ) :
    admissibleDivCosetPairs n =
      (Nat.divisors n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 * (3 * p.2 - 2) < n) := rfl
@[grind =] theorem mem_admissibleDivCosetPairs_iff {n d m : ℕ} (hn : 1 ≤ n) :
    (d, m) ∈ admissibleDivCosetPairs n ↔ d ∣ n ∧ 1 ≤ m ∧ d * (3 * m - 2) < n := by
  rw [admissibleDivCosetPairs_def, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors,
    Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨hd, _⟩, hm1, _⟩, hlt⟩ ↦ ⟨hd, hm1, hlt⟩, fun ⟨hd, hm1, hlt⟩ ↦ ⟨⟨⟨hd, by omega⟩,
    hm1, by have := Nat.le_mul_of_pos_left (3 * m - 2) (Nat.pos_of_dvd_of_pos hd hn); omega⟩, hlt⟩⟩

/-- Maximum parameter $a_{\max}(q)$ of a planar balanced quasi-arc in $\mathrm{PG}(2, q)$. -/
@[expose] def planarMaxQuasiArcParam (q : ℕ) : ℕ := (admissibleDivCosetPairs (q - 1)).sup
    (fun p ↦ min (p.1 * p.2) ((q - 1) - p.1 * (2 * p.2 - 1)))
theorem planarMaxQuasiArcParam_def (q : ℕ) :
    planarMaxQuasiArcParam q = (admissibleDivCosetPairs (q - 1)).sup
      (fun p ↦ min (p.1 * p.2) ((q - 1) - p.1 * (2 * p.2 - 1))) := rfl
@[simp] theorem planarMaxQuasiArcParam_two : planarMaxQuasiArcParam 2 = 0 := by decide
private lemma admissibleDivCosetPair_min_eq_mul {n d m : ℕ} (hn : 1 ≤ n)
    (hdm : (d, m) ∈ admissibleDivCosetPairs n) :
    min (d * m) (n - d * (2 * m - 1)) = d * m ∧ d * (2 * m - 1) + d * m ≤ n := by
  obtain ⟨⟨c, hc⟩, hm1, hlt⟩ := (mem_admissibleDivCosetPairs_iff hn).mp hdm
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨c, hc⟩ hn
  have hc_gt : 3 * m - 2 < c := Nat.lt_of_mul_lt_mul_left (a := d) (hc ▸ hlt)
  have hsum_le : d * (2 * m - 1) + d * m ≤ n := by
    rw [← mul_add, show 2 * m - 1 + m = 3 * m - 1 by omega]
    exact (Nat.mul_le_mul_left d (by omega : 3 * m - 1 ≤ c)).trans hc.symm.le
  exact ⟨min_eq_left (by omega), hsum_le⟩

/-- **Extremal parameter upper bound**: $a \le \mathrm{planarMaxQuasiArcParam}(|F|)$. -/
theorem le_planarMaxQuasiArcParam_of_isBalancedQuasiArc {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 2 F)} (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) a S) :
    a ≤ planarMaxQuasiArcParam (Fintype.card F) := by
  classical
  by_cases ha0 : a = 0; · subst ha0; exact Nat.zero_le _
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hhalf := two_mul_le_card_sub_one_of_isBalancedQuasiArc_pg_two hS
  set n := Fintype.card F - 1; have hn_ne : n ≠ 0 := (by omega)
  obtain ⟨A, B, hA, hB, hAB_le⟩ := exists_isBalancedQuasiArc_pg_two_iff_mul_card.mp ⟨S, hS⟩
  let A' := (Set.toFinite A).toFinset; let B' := (Set.toFinite B).toFinset
  have hA' : #A' = a := (by simpa [A', ← Set.ncard_coe_finset] using hA)
  have hB' : #B' = a := (by simpa [B', ← Set.ncard_coe_finset] using hB)
  have hAB' : #(A' * B') = Set.ncard (A * B) :=
    (by rw [← Set.ncard_coe_finset, Finset.coe_mul]; simp [A', B'])
  have hcyc := cyclicMinProdBound_le_card_mul ha1 hA' hB'; rw [Fintype.card_units, hAB'] at hcyc
  have hmin_le : cyclicMinProdBound n a ≤ n - a := by
    change cyclicMinProdBound n a ≤ (A * B).ncard at hcyc; omega
  rw [cyclicMinProdBound_def] at hmin_le; split_ifs at hmin_le with hn0
  · exact absurd hn0 hn_ne
  · obtain ⟨d, hd_mem, hd_eq⟩ := Finset.exists_mem_eq_inf'
      (Nat.nonempty_divisors.mpr hn_ne) (fun d' ↦ d' * (2 * ((a + d' - 1) / d') - 1))
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd_mem
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    set m := (a + d - 1) / d; have hm1 : 1 ≤ m := Nat.div_pos (by omega) hd1; rw [hd_eq] at hmin_le
    have ha_lo : d * (m - 1) < a := mul_pred_ceil_lt_of_pos ha1 hd1
    have h3m : d * (3 * m - 2) < n := by
      have : d * (m - 1) + d * (2 * m - 1) = d * (3 * m - 2) :=
        (by rw [← mul_add, show m - 1 + (2 * m - 1) = 3 * m - 2 by omega])
      omega
    rw [planarMaxQuasiArcParam_def]
    exact (le_min (le_mul_ceil hd1) (by omega : a ≤ n - d * (2 * m - 1))).trans (Finset.le_sup
      (f := fun p : ℕ × ℕ ↦ min (p.1 * p.2) (n - p.1 * (2 * p.2 - 1)))
      ((mem_admissibleDivCosetPairs_iff (by omega)).mpr ⟨hd_dvd, hm1, h3m⟩))
theorem exists_admissibleDivCosetPair_eq_planarMaxQuasiArcParam {q : ℕ} (hq : 3 ≤ q) :
    ∃ p ∈ admissibleDivCosetPairs (q - 1),
      min (p.1 * p.2) ((q - 1) - p.1 * (2 * p.2 - 1)) = planarMaxQuasiArcParam q := by
  have h11 : (1, 1) ∈ admissibleDivCosetPairs (q - 1) :=
    (mem_admissibleDivCosetPairs_iff (by omega)).mpr ⟨one_dvd _, le_rfl, by omega⟩
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup (admissibleDivCosetPairs (q - 1)) ⟨(1, 1), h11⟩
    (fun p ↦ min (p.1 * p.2) ((q - 1) - p.1 * (2 * p.2 - 1)))
  exact ⟨p, hp, hpeq.symm⟩

/-- **Explicit coset construction** for extremal planar balanced quasi-arcs. -/
theorem isBalancedQuasiArc_coset_construction {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) {d m : ℕ}
    (hdm : (d, m) ∈ admissibleDivCosetPairs (Fintype.card F - 1))
    (hmax : min (d * m) ((Fintype.card F - 1) - d * (2 * m - 1)) =
      planarMaxQuasiArcParam (Fintype.card F))
    {g : Fˣ} (hg : Subgroup.zpowers g = ⊤) {H : Subgroup Fˣ} (hH : Nat.card H = d)
    {R : Set Fˣ} (hRsub : R ⊆ (g ^ (m - 1)) • (H : Set Fˣ))
    (hRcard : Set.ncard R = planarMaxQuasiArcParam (Fintype.card F) - (m - 1) * d) :
    let aMax := planarMaxQuasiArcParam (Fintype.card F)
    let A : Set Fˣ := (⋃ i ∈ Finset.range (m - 1), (g ^ i) • (H : Set Fˣ)) ∪ R
    aMax = d * m ∧ R = (g ^ (m - 1)) • (H : Set Fˣ) ∧
      Set.ncard A = aMax ∧ Set.ncard (A * A) = d * (2 * m - 1) ∧
      d * (2 * m - 1) ≤ (Fintype.card F - 1) - aMax ∧
      (∀ C : Set Fˣ, C ⊆ (A * A)ᶜ → Set.ncard C = aMax →
        IsBalancedQuasiArc (fundamentalPoint 2 F) aMax (planarQuasiArcSet A A C)) ∧
      ∃ C : Set Fˣ, C ⊆ (A * A)ᶜ ∧ Set.ncard C = aMax := by
  classical
  set n := Fintype.card F - 1; set aMax := planarMaxQuasiArcParam (Fintype.card F)
  have hn1 : 1 ≤ n := (by omega)
  obtain ⟨hd_dvd, hm1, _⟩ := (mem_admissibleDivCosetPairs_iff hn1).mp hdm
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hn1
  obtain ⟨hmin_eq, hsum_le⟩ := admissibleDivCosetPair_min_eq_mul hn1 hdm
  have haMax_eq : aMax = d * m := (by rw [← hmax, hmin_eq])
  change d ∣ Fintype.card F - 1 at hd_dvd
  change d * (2 * m - 1) + d * m ≤ Fintype.card F - 1 at hsum_le
  rw [← Fintype.card_units (α := F)] at hd_dvd hsum_le
  have hmN : 2 * m - 1 ≤ Fintype.card Fˣ / d := by
    have h2m_le : d * (2 * m - 1) ≤ Fintype.card Fˣ := (by omega)
    rw [← Nat.div_mul_cancel hd_dvd, mul_comm (Fintype.card Fˣ / d) d] at h2m_le
    exact Nat.le_of_mul_le_mul_left h2m_le hd1
  let Hfin : Finset Fˣ := Finset.univ.filter (· ∈ H)
  let Rfin : Finset Fˣ := (Set.toFinite R).toFinset
  have hHfin_mem : ∀ x, x ∈ Hfin ↔ x ∈ H := fun x ↦ by simp [Hfin]
  have hHfin_coe : (Hfin : Set Fˣ) = (H : Set Fˣ) := (by ext x; simp [Hfin])
  have hRfin_sub : Rfin ⊆ (g ^ (m - 1)) • Hfin := fun x hx ↦ by
    rw [← Finset.mem_coe, Finset.coe_smul_finset, hHfin_coe]
    exact hRsub ((Set.Finite.mem_toFinset _).mp hx)
  have hRfin_card : #Rfin = aMax - (m - 1) * d :=
    (by simpa [Rfin, ← Set.ncard_coe_finset] using hRcard)
  have ha_lo : d * (m - 1) < aMax :=
    (by rw [haMax_eq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hd1)
  obtain ⟨hA_fin, _, hfull⟩ := coset_union_construction hg hd_dvd hd1 hm1 ha_lo hmN hH Hfin
    hHfin_mem hRfin_sub hRfin_card
  obtain ⟨hR_eq_fin, hAA_fin⟩ := hfull haMax_eq
  have hR_eq : R = (g ^ (m - 1)) • (H : Set Fˣ) := by
    rw [← Set.Finite.coe_toFinset (Set.toFinite R)]; change (Rfin : Set Fˣ) = _
    rw [hR_eq_fin, Finset.coe_smul_finset, hHfin_coe]
  let Afin : Finset Fˣ := ((Finset.range (m - 1)).biUnion fun i ↦ (g ^ i) • Hfin) ∪ Rfin
  have hA_coe : (Afin : Set Fˣ) = (⋃ i ∈ Finset.range (m - 1), (g ^ i) • (H : Set Fˣ)) ∪ R :=
    (by ext x; simp [Afin, hHfin_coe, Rfin])
  have hA_card : Set.ncard ((⋃ i ∈ Finset.range (m - 1), (g ^ i) • (H : Set Fˣ)) ∪ R) = aMax :=
    (by rw [← hA_coe, Set.ncard_coe_finset]; exact hA_fin)
  have hAA_card :
      Set.ncard (((⋃ i ∈ Finset.range (m - 1), (g ^ i) • (H : Set Fˣ)) ∪ R) *
        ((⋃ i ∈ Finset.range (m - 1), (g ^ i) • (H : Set Fˣ)) ∪ R)) = d * (2 * m - 1) :=
    (by rw [← hA_coe, ← Finset.coe_mul, Set.ncard_coe_finset]; exact hAA_fin)
  refine ⟨haMax_eq, hR_eq, hA_card, hAA_card,
    by rw [Fintype.card_units] at hsum_le; omega, fun C hCsub hCcard ↦ ?_, ?_⟩
  · rw [isBalancedQuasiArc_planarQuasiArcSet_iff]
    exact ⟨Set.disjoint_right.mpr fun _ hzC hzAA ↦ hCsub hzC hzAA, hA_card, hA_card, hCcard⟩
  · set A : Set Fˣ := (⋃ i ∈ Finset.range (m - 1), (g ^ i) • (H : Set Fˣ)) ∪ R
    let AA' := (Set.toFinite (A * A)).toFinset
    obtain ⟨C', hC'sub, hC'card⟩ := Finset.exists_subset_card_eq (by
      rw [Finset.card_compl, Fintype.card_units, show #AA' = d * (2 * m - 1) from
        (by simpa [AA', ← Set.ncard_coe_finset] using hAA_card)]
      exact Nat.le_sub_of_add_le'
        (by rw [Fintype.card_units] at hsum_le; rw [haMax_eq]; exact hsum_le) : aMax ≤ #AA'ᶜ)
    exact ⟨(C' : Set Fˣ), fun x hx ↦ by simpa [AA'] using hC'sub (Finset.mem_coe.mp hx),
      by simpa [Set.ncard_coe_finset] using hC'card⟩

/-- **Extremal parameter sharpness**: existence of balanced quasi-arcs attaining
$a_{\max}(|F|)$. -/
theorem exists_isBalancedQuasiArc_planarMaxQuasiArcParam (F : Type*) [Field F] [Fintype F] :
    ∃ S : Set (PG 2 F),
      IsBalancedQuasiArc (fundamentalPoint 2 F) (planarMaxQuasiArcParam (Fintype.card F)) S := by
  classical
  by_cases hq3 : 3 ≤ Fintype.card F
  · obtain ⟨⟨d, m⟩, hdm, hmax⟩ := exists_admissibleDivCosetPair_eq_planarMaxQuasiArcParam hq3
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Fˣ)
    obtain ⟨hd_dvd, hm1, _⟩ :=
      (mem_admissibleDivCosetPairs_iff (by omega : 1 ≤ Fintype.card F - 1)).mp hdm
    rw [← Fintype.card_units (α := F)] at hd_dvd
    let H : Subgroup Fˣ := Subgroup.zpowers (g ^ (Fintype.card Fˣ / d))
    have hH_card : Nat.card H = d := card_zpowers_div_eq hg hd_dvd
    have haMax_eq : planarMaxQuasiArcParam (Fintype.card F) = d * m :=
      (by simpa [(admissibleDivCosetPair_min_eq_mul (by omega) hdm).1] using hmax.symm)
    have hRcard : Set.ncard ((g ^ (m - 1)) • (H : Set Fˣ)) =
        planarMaxQuasiArcParam (Fintype.card F) - (m - 1) * d := by
      have hm_eq : (m - 1) * d + d = m * d := (by rw [← add_one_mul, Nat.sub_add_cancel hm1])
      rw [show planarMaxQuasiArcParam (Fintype.card F) - (m - 1) * d = d by
          rw [haMax_eq, mul_comm d m, ← hm_eq]; omega,
        show (g ^ (m - 1)) • (H : Set Fˣ) = ((fun x : Fˣ ↦ g ^ (m - 1) * x) '' (H : Set Fˣ))
          from rfl, Set.ncard_image_of_injective _ (mul_right_injective _),
        ← Nat.card_coe_set_eq (H : Set Fˣ)]
      exact hH_card
    obtain ⟨_, _, _, _, _, hcons, C, hCsub, hCcard⟩ :=
      isBalancedQuasiArc_coset_construction hq3 hdm hmax hg hH_card Set.Subset.rfl hRcard
    exact ⟨_, hcons C hCsub hCcard⟩
  · have hq2 : Fintype.card F = 2 := (by have := Fintype.one_lt_card (α := F); omega)
    rw [hq2, planarMaxQuasiArcParam_two]
    exact ⟨planarQuasiArcSet ∅ ∅ ∅, isBalancedQuasiArc_planarQuasiArcSet_iff.mpr (by simp)⟩

/-- **Odd-$q$ Corollary**: for odd $q \ge 3$, $a_{\max}(q) = (q - 1)/2$. -/
theorem planarMaxQuasiArcParam_of_odd {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q) :
    planarMaxQuasiArcParam q = (q - 1) / 2 ∧
      ((q - 1) / 2, 1) ∈ admissibleDivCosetPairs (q - 1) ∧
      min (((q - 1) / 2) * 1) ((q - 1) - ((q - 1) / 2) * (2 * 1 - 1)) = (q - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hodd; have hk1 : 1 ≤ k := (by omega)
  have hsub : 2 * k + 1 - 1 = 2 * k := (by omega); have hhalf : (2 * k) / 2 = k := (by omega)
  have hmem : (k, 1) ∈ admissibleDivCosetPairs (2 * k) :=
    (mem_admissibleDivCosetPairs_iff (by omega)).mpr ⟨⟨2, by ring⟩, le_rfl, by omega⟩
  have hmin : min (k * 1) (2 * k - k * (2 * 1 - 1)) = k :=
    (by rw [mul_one, show 2 * k - k * (2 * 1 - 1) = k by omega, min_self])
  have hsup_le : planarMaxQuasiArcParam (2 * k + 1) ≤ k := by
    rw [planarMaxQuasiArcParam_def, hsub]; refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨_, hm1, hlt⟩ := (mem_admissibleDivCosetPairs_iff (by omega)).mp hp
    have := Nat.mul_le_mul_left p.1 (by omega : 2 * p.2 - 1 ≤ 3 * p.2 - 2) |>.trans hlt.le
    have : p.1 * (2 * p.2 - 1) = p.1 * p.2 + p.1 * (p.2 - 1) :=
      (by rw [show 2 * p.2 - 1 = p.2 + (p.2 - 1) by omega, mul_add])
    have := min_le_left (p.1 * p.2) (2 * k - p.1 * (2 * p.2 - 1))
    have := min_le_right (p.1 * p.2) (2 * k - p.1 * (2 * p.2 - 1)); omega
  have hle_sup : k ≤ planarMaxQuasiArcParam (2 * k + 1) := by
    rw [planarMaxQuasiArcParam_def, hsub]; exact hmin.symm.le.trans (Finset.le_sup
      (f := fun p : ℕ × ℕ ↦ min (p.1 * p.2) (2 * k - p.1 * (2 * p.2 - 1))) hmem)
  exact ⟨by rw [Nat.le_antisymm hsup_le hle_sup, hsub, hhalf],
    by rw [hsub, hhalf]; exact hmem, by rw [hsub, hhalf]; exact hmin⟩

/-- **Remark benchmark at $q = 16$**: $\mathrm{planarMaxQuasiArcParam}(16) = 6$. -/
theorem planarMaxQuasiArcParam_sixteen :
    planarMaxQuasiArcParam 16 = 6 ∧ (3, 2) ∈ admissibleDivCosetPairs 15 ∧
      min (3 * 2) (15 - 3 * (2 * 2 - 1)) = 6 ∧ (16 - 1) / 3 < planarMaxQuasiArcParam 16 := by decide

end MainPlanarTheorem
end Papers.arxiv_2608_19550
