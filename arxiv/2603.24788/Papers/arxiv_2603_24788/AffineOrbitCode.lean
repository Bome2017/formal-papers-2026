module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Itzhak Tamo, "Algebraic
   Expander Codes", arXiv:2603.24788 (v1), https://arxiv.org/abs/2603.24788. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24788.BaseDegree
public import Papers.arxiv_2603_24788.AffineGroup
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.GroupTheory.Coset.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card

/-!
# Affine Orbit Evaluation Codes, Local RS Constraints, and Coset Bipartite Graph

This module formalizes Sections 2.3–2.5 of Swastik Kopparty and Itzhak Tamo,
*Algebraic Expander Codes* (`arXiv:2603.24788v1`):

- **Message space $\mathcal{W}_{r,D}$ and evaluation code $\mathcal{C}(G, H; r, D)$**
  (Section 2.3): `messageSpace`, `evalCode`, `finrank_evalCode`,
  `evalCode_le_reedSolomonCode`, `hammingMinDist_evalCode_ge`, `evalCode_le_of_le`,
  `finrank_messageSpace_ge_counting`, and `rate_evalCode_ge_counting`.
- **Local RS constraints & bipartite coset graph $\mathsf{B}(G, H)$** (Sections 2.4 & 2.5):
  `cosetPoint`, `cosetRestrict`, `cosetRestrict_mem_reedSolomonCode_left` / `_right`,
  `cosetGraph G H`, `degree_cosetGraph_inl` / `_inr`, `cosetInterEquiv`,
  `card_cosetInter_eq_card_inf`, `card_cosetInter_eq_one_iff_disjoint`, and
  `mem_evalCode_card_iff_tanner`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_24788

open Polynomial

/-! ### Section 2.3: Message Space $\mathcal{W}_{r, D}$ and Evaluation Code $\mathcal{C}$ -/

section MessageSpaceAndCode

variable {F : Type*} [Field F]

private lemma baseDegree_eq_bot_of_natDegree_eq_zero {u : F[X]} (hu0 : u.natDegree = 0)
    (huz : u ≠ 0) (f : F[X]) : baseDegree u f = ⊥ := by
  have hcoeff0 : u.coeff 0 ≠ 0 := fun h0 ↦
    huz (by rw [Polynomial.eq_C_of_natDegree_eq_zero hu0, h0, map_zero])
  have humonic : u * C u.leadingCoeff⁻¹ = 1 := by
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hu0]
    rw [Polynomial.leadingCoeff_C]; simp [← C_mul, hcoeff0]
  have hzero : ∀ (i : ℕ) (p : F[X]), baseExpansion u p i = 0 := fun i ↦ by
    induction i with
    | zero => intro p; rw [baseExpansion_def_zero, humonic, Polynomial.modByMonic_one]
    | succ j ih => intro p; rw [baseExpansion_def_succ, humonic]; exact ih _
  rw [baseDegree_def, Finset.sup_eq_bot_iff]
  intro i _; rw [hzero i f]; exact Polynomial.degree_zero

private lemma eq_zero_of_baseDegree_zero_lt {f : F[X]} (hf : baseDegree (0 : F[X]) f < 0) :
    f = 0 := by
  have hbot : baseDegree (0 : F[X]) f = ⊥ := by
    cases hdeg : baseDegree (0 : F[X]) f with
    | bot => rfl
    | coe d =>
      rw [hdeg] at hf
      exact absurd hf (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d)))
  have hc0 : (baseExpansion (0 : F[X]) f 0).degree ≤ ⊥ := by
    rw [← hbot, baseDegree_def]
    exact Finset.le_sup (f := fun i ↦ (baseExpansion 0 f i).degree)
      (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  rw [baseExpansion_def_zero] at hc0
  simpa using Polynomial.degree_eq_bot.mp (le_bot_iff.mp hc0)

private lemma baseDegree_add_lt_ceil (u f₁ f₂ : F[X]) (r : ℝ)
    (hf₁ : baseDegree u f₁ < (Nat.ceil (r * u.natDegree) : WithBot ℕ))
    (hf₂ : baseDegree u f₂ < (Nat.ceil (r * u.natDegree) : WithBot ℕ)) :
    baseDegree u (f₁ + f₂) < (Nat.ceil (r * u.natDegree) : WithBot ℕ) := by
  by_cases hu : 0 < u.natDegree
  · exact lt_of_le_of_lt (baseDegree_add_le hu f₁ f₂) (max_lt hf₁ hf₂)
  · have hu0 : u.natDegree = 0 := Nat.eq_zero_of_not_pos hu
    have hceil : Nat.ceil (r * (u.natDegree : ℝ)) = 0 := by simp [hu0]
    rw [hceil, Nat.cast_zero] at hf₁ hf₂ ⊢
    by_cases huz : u = 0
    · subst huz; rw [eq_zero_of_baseDegree_zero_lt hf₁, zero_add]; exact hf₂
    · rw [baseDegree_eq_bot_of_natDegree_eq_zero hu0 huz]; exact WithBot.bot_lt_coe 0

private lemma baseDegree_smul_lt_ceil (u : F[X]) (a : F) (f : F[X]) (r : ℝ)
    (hf : baseDegree u f < (Nat.ceil (r * u.natDegree) : WithBot ℕ)) :
    baseDegree u (a • f) < (Nat.ceil (r * u.natDegree) : WithBot ℕ) := by
  by_cases hu : 0 < u.natDegree
  · rw [Polynomial.smul_eq_C_mul]; exact lt_of_le_of_lt (baseDegree_C_mul_le hu a f) hf
  · have hu0 : u.natDegree = 0 := Nat.eq_zero_of_not_pos hu
    have hceil : Nat.ceil (r * (u.natDegree : ℝ)) = 0 := by simp [hu0]
    rw [hceil, Nat.cast_zero] at hf ⊢
    by_cases huz : u = 0
    · subst huz; rw [eq_zero_of_baseDegree_zero_lt hf, smul_zero]; simp
    · rw [baseDegree_eq_bot_of_natDegree_eq_zero hu0 huz]; exact WithBot.bot_lt_coe 0

/-- The message subspace `W_{r, D} ≤ F[X]` consisting of polynomials `f` with `deg(f) < D`,
`deg_g(f) < r * deg(g)`, and `deg_h(f) < r * deg(h)`. -/
noncomputable def messageSpace (g h : F[X]) (r : ℝ) (D : ℕ) : Submodule F F[X] where
  carrier := { f : F[X] | f.degree < (D : WithBot ℕ) ∧
    baseDegree g f < (Nat.ceil (r * g.natDegree) : WithBot ℕ) ∧
    baseDegree h f < (Nat.ceil (r * h.natDegree) : WithBot ℕ) }
  zero_mem' := ⟨by simp, by simp, by simp⟩
  add_mem' := fun ⟨hd₁, hg₁, hh₁⟩ ⟨hd₂, hg₂, hh₂⟩ ↦
    ⟨lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hd₁ hd₂),
      baseDegree_add_lt_ceil g _ _ r hg₁ hg₂, baseDegree_add_lt_ceil h _ _ r hh₁ hh₂⟩
  smul_mem' := by
    rintro a _ ⟨hd, hg, hh⟩
    exact ⟨lt_of_le_of_lt (Polynomial.degree_smul_le a _) hd,
      baseDegree_smul_lt_ceil g a _ r hg, baseDegree_smul_lt_ceil h a _ r hh⟩

/-- Carrier definition of `messageSpace`. -/
theorem messageSpace_def (g h : F[X]) (r : ℝ) (D : ℕ) :
    (messageSpace g h r D : Set F[X]) = { f : F[X] | f.degree < (D : WithBot ℕ) ∧
      baseDegree g f < (Nat.ceil (r * g.natDegree) : WithBot ℕ) ∧
      baseDegree h f < (Nat.ceil (r * h.natDegree) : WithBot ℕ) } := (rfl)

/-- Membership characterization for `messageSpace g h r D`. -/
@[simp]
theorem mem_messageSpace {g h : F[X]} {r : ℝ} {D : ℕ} {f : F[X]} :
    f ∈ messageSpace g h r D ↔ f.degree < (D : WithBot ℕ) ∧
      baseDegree g f < (Nat.ceil (r * g.natDegree) : WithBot ℕ) ∧
      baseDegree h f < (Nat.ceil (r * h.natDegree) : WithBot ℕ) := Iff.rfl

/-- Real-valued coefficient-degree characterization of membership in `messageSpace g h r D`. -/
theorem mem_messageSpace_iff_natDegree {g h : F[X]} (hg : 0 < g.natDegree)
    (hh : 0 < h.natDegree) (r : ℝ) (D : ℕ) (f : F[X]) :
    f ∈ messageSpace g h r D ↔ f.degree < (D : WithBot ℕ) ∧
      (∀ i, baseExpansion g f i = 0 ∨ ((baseExpansion g f i).natDegree : ℝ) < r * g.natDegree) ∧
      (∀ i, baseExpansion h f i = 0 ∨ ((baseExpansion h f i).natDegree : ℝ) < r * h.natDegree) := by
  rw [mem_messageSpace, baseDegree_lt_ceil_iff hg f (r * g.natDegree),
    baseDegree_lt_ceil_iff hh f (r * h.natDegree)]

/-- Every message polynomial in `messageSpace g h r D` has degree strictly less than `D`. -/
theorem messageSpace_le_degreeLT (g h : F[X]) (r : ℝ) (D : ℕ) :
    messageSpace g h r D ≤ Polynomial.degreeLT F D := fun _ hf ↦ Polynomial.mem_degreeLT.mpr hf.1

/-- `F`-linear polynomial evaluation map `F[X] →ₗ[F] (ι → F)` along `α : ι → F`. -/
noncomputable def polyEvalLinearMap {ι : Type*} (α : ι → F) : F[X] →ₗ[F] (ι → F) where
  toFun f i := f.eval (α i); map_add' f₁ f₂ := by ext i; simp
  map_smul' a f := by ext i; simp

/-- Defining formula for `polyEvalLinearMap`. -/
theorem polyEvalLinearMap_def {ι : Type*} (α : ι → F) :
    polyEvalLinearMap α =
      { toFun := fun f i ↦ f.eval (α i)
        map_add' := fun f₁ f₂ ↦ by ext i; simp
        map_smul' := fun a f ↦ by ext i; simp } := (rfl)

/-- Pointwise evaluation of `polyEvalLinearMap α`. -/
@[simp]
theorem polyEvalLinearMap_apply {ι : Type*} (α : ι → F) (f : F[X]) (i : ι) :
    polyEvalLinearMap α f i = f.eval (α i) := (rfl)

/-- The algebraic orbit evaluation code `C(G, H; r, D) ≤ (orbit A α → F)`. -/
noncomputable def evalCode [Fintype F] (A : Subgroup (F ≃ᵃ[F] F)) (α : F)
    (g h : F[X]) (r : ℝ) (D : ℕ) : TauCeti.LinearCode F (orbit A α) :=
  (messageSpace g h r D).map (polyEvalLinearMap (Subtype.val : orbit A α → F))

/-- Defining formula for `evalCode`. -/
theorem evalCode_def [Fintype F] (A : Subgroup (F ≃ᵃ[F] F)) (α : F)
    (g h : F[X]) (r : ℝ) (D : ℕ) :
    evalCode A α g h r D =
      (messageSpace g h r D).map (polyEvalLinearMap (Subtype.val : orbit A α → F)) := (rfl)

/-- Membership in `evalCode A α g h r D`. -/
@[simp]
theorem mem_evalCode [Fintype F] {A : Subgroup (F ≃ᵃ[F] F)} {α : F}
    {g h : F[X]} {r : ℝ} {D : ℕ} {c : orbit A α → F} :
    c ∈ evalCode A α g h r D ↔
      ∃ f ∈ messageSpace g h r D, ∀ x : orbit A α, f.eval x.1 = c x := by
  rw [evalCode_def, Submodule.mem_map]
  exact exists_congr fun f ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ congrFun h x, fun h ↦ funext h⟩

/-- Proposition (Section 2.3): `evalCode A α g h r D` is a subcode of the Reed–Solomon code of
degree bound `D` on `orbit A α`. -/
theorem evalCode_le_reedSolomonCode [Fintype F] (A : Subgroup (F ≃ᵃ[F] F)) (α : F)
    (g h : F[X]) (r : ℝ) (D : ℕ) :
    evalCode A α g h r D ≤ TauCeti.reedSolomonCode (Subtype.val : orbit A α → F) D := by
  intro c hc; obtain ⟨f, hf, hfc⟩ := mem_evalCode.mp hc; rw [TauCeti.mem_reedSolomonCode]
  exact ⟨f, Polynomial.mem_degreeLT.mpr hf.1, fun x ↦ by simp [hfc x]⟩

/-- Proposition (Section 2.3): when `D ≤ (orbit A α).card`, evaluation on `orbit A α` is
injective on `messageSpace g h r D`, so
`finrank F (evalCode A α g h r D) = finrank F (messageSpace g h r D)`. -/
theorem finrank_evalCode [Fintype F] (A : Subgroup (F ≃ᵃ[F] F)) (α : F)
    (g h : F[X]) (r : ℝ) {D : ℕ} (hD : D ≤ (orbit A α).card) :
    Module.finrank F (evalCode A α g h r D) = Module.finrank F (messageSpace g h r D) := by
  let ev : messageSpace g h r D →ₗ[F] (orbit A α → F) :=
    (polyEvalLinearMap (Subtype.val : orbit A α → F)).domRestrict (messageSpace g h r D)
  have hrange : LinearMap.range ev = evalCode A α g h r D := by
    rw [evalCode_def, LinearMap.range_domRestrict]
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]; rintro ⟨f, hf⟩ h0
    have hrs : TauCeti.grsEvalLinearMap (Subtype.val : orbit A α → F) 1 D
        ⟨f, Polynomial.mem_degreeLT.mpr hf.1⟩ = 0 := by ext x; simpa [ev] using congrFun h0 x
    have hf0 : (⟨f, Polynomial.mem_degreeLT.mpr hf.1⟩ : Polynomial.degreeLT F D) = 0 :=
      TauCeti.injective_grsEvalLinearMap Subtype.val_injective 1
        (by rw [Fintype.card_coe]; exact hD) (hrs.trans (map_zero _).symm)
    exact Subtype.ext (congrArg (Subtype.val : Polynomial.degreeLT F D → F[X]) hf0)
  rw [← hrange]; exact (LinearEquiv.ofInjective ev hinj).finrank_eq.symm

/-- Proposition (Section 2.3): any non-trivial `evalCode A α g h r D` with `D ≤ (orbit A α).card`
has minimum Hamming distance at least `(orbit A α).card - D + 1`. -/
theorem hammingMinDist_evalCode_ge [Fintype F] [DecidableEq F] (A : Subgroup (F ≃ᵃ[F] F)) (α : F)
    (g h : F[X]) (r : ℝ) {D : ℕ} (hne : evalCode A α g h r D ≠ ⊥) (hD : D ≤ (orbit A α).card) :
    (orbit A α).card - D + 1 ≤
      (evalCode A α g h r D : Set (orbit A α → F)).hammingMinDist := by
  have hne_add : (evalCode A α g h r D).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hlb : (orbit A α).card - D + 1 ≤
      ((evalCode A α g h r D).toAddSubgroup : Set (orbit A α → F)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]; intro c hc hc0
    have hc_rs := evalCode_le_reedSolomonCode A α g h r D hc
    obtain ⟨f, hf, hfc⟩ := TauCeti.mem_reedSolomonCode.mp hc_rs
    have hD1 : 1 ≤ D := by
      by_contra h0; have hDz : D = 0 := by omega
      subst hDz; rw [TauCeti.reedSolomonCode_zero, Submodule.mem_bot] at hc_rs; exact hc0 hc_rs
    have hceval : TauCeti.grsEvalLinearMap (Subtype.val : orbit A α → F) 1 D ⟨f, hf⟩ = c := by
      ext x; simpa using hfc x
    have hfne : (⟨f, hf⟩ : Polynomial.degreeLT F D) ≠ 0 := fun hf0 ↦
      hc0 (by rw [← hceval, hf0, map_zero])
    rw [← hceval]
    have hcard : D ≤ Fintype.card (orbit A α) := by rw [Fintype.card_coe]; exact hD
    simpa using TauCeti.card_sub_add_one_le_hammingNorm_grsEvalLinearMap
      Subtype.val_injective 1 hD1 hcard hfne
  simpa only [Submodule.coe_toAddSubgroup] using hlb

/-- Monotonicity of `messageSpace g h r D` in the global degree bound `D`. -/
theorem messageSpace_mono (g h : F[X]) (r : ℝ) {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    messageSpace g h r D₁ ≤ messageSpace g h r D₂ := fun _ hf ↦
  ⟨lt_of_lt_of_le hf.1 (Nat.cast_le.mpr hD), hf.2.1, hf.2.2⟩

/-- Subcode containment (Sections 2.3 & 2.5): for `D₁ ≤ D₂`, `evalCode A α g h r D₁` is a subcode
of `evalCode A α g h r D₂`; in particular, for `D ≤ Fintype.card A`, `evalCode A α g h r D` is a
subcode of the full-degree Tanner code `evalCode A α g h r (Fintype.card A)`. -/
theorem evalCode_le_of_le [Fintype F] (A : Subgroup (F ≃ᵃ[F] F)) (α : F)
    (g h : F[X]) (r : ℝ) {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    evalCode A α g h r D₁ ≤ evalCode A α g h r D₂ :=
  Submodule.map_mono (messageSpace_mono g h r hD)

private noncomputable def singleBaseMessageSubspace (u : F[X]) (r : ℝ) (D : ℕ) :
    Submodule F F[X] where
  carrier := { f : F[X] | f.degree < (D : WithBot ℕ) ∧
    baseDegree u f < (Nat.ceil (r * u.natDegree) : WithBot ℕ) }
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := fun ⟨hd₁, hu₁⟩ ⟨hd₂, hu₂⟩ ↦
    ⟨lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hd₁ hd₂),
      baseDegree_add_lt_ceil u _ _ r hu₁ hu₂⟩
  smul_mem' := by
    rintro a _ ⟨hd, hu⟩
    exact ⟨lt_of_le_of_lt (Polynomial.degree_smul_le a _) hd,
      baseDegree_smul_lt_ceil u a _ r hu⟩

private lemma linearIndependent_of_natDegree_inj {ι : Type*}
    {f : ι → F[X]} (hne : ∀ i, f i ≠ 0)
    (hinj : Function.Injective fun i ↦ (f i).natDegree) :
    LinearIndependent F f := by
  classical
  rw [linearIndependent_iff']; intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro c hsum i hi
    obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun j ↦ (f j).natDegree) ⟨i, hi⟩
    have hcoeff0 : Polynomial.lcoeff F (f i₀).natDegree (∑ j ∈ s, c j • f j) = 0 := by
      rw [hsum, map_zero]
    rw [map_sum, Finset.sum_eq_single i₀] at hcoeff0
    · rw [map_smul, Polynomial.lcoeff_apply, smul_eq_mul,
        Polynomial.coeff_natDegree, mul_eq_zero] at hcoeff0
      have hci₀ : c i₀ = 0 :=
        hcoeff0.resolve_right (Polynomial.leadingCoeff_ne_zero.mpr (hne i₀))
      by_cases hii₀ : i = i₀
      · rwa [hii₀]
      · have hsum' : ∑ j ∈ s.erase i₀, c j • f j = 0 := by
          have hs_eq := Finset.add_sum_erase s (fun j ↦ c j • f j) hi₀
          rw [hci₀, zero_smul, zero_add] at hs_eq; exact hs_eq.trans hsum
        exact ih (s.erase i₀) (Finset.erase_ssubset hi₀) c hsum' i
          (Finset.mem_erase.mpr ⟨hii₀, hi⟩)
    · intro j hj hji₀
      rw [map_smul, Polynomial.lcoeff_apply, smul_eq_mul]
      have hlt : (f j).natDegree < (f i₀).natDegree :=
        lt_of_le_of_ne (hmax j hj) (fun h ↦ hji₀ (hinj h))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · intro hnot; exact (hnot hi₀).elim

private lemma finrank_singleBaseMessageSubspace_ge {u : F[X]} (hu : 0 < u.natDegree)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (D : ℕ) :
    (D : ℝ) * r ≤ (Module.finrank F (singleBaseMessageSubspace u r D) : ℝ) := by
  classical
  let d : ℕ := u.natDegree
  let k : ℕ := Nat.ceil (r * (d : ℝ))
  have hk_le : k ≤ d := Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
  let q : ℕ := D / d
  let s : ℕ := D % d
  have hqd : q * d + s = D := by dsimp only [q, s]; rw [mul_comm]; exact Nat.div_add_mod D d
  have hs_lt : s < d := Nat.mod_lt D hu
  let A₁ : Finset (ℕ × ℕ) := Finset.range q ×ˢ Finset.range k
  let A₂ : Finset (ℕ × ℕ) := {q} ×ˢ Finset.range (min k s)
  let A : Finset (ℕ × ℕ) := A₁ ∪ A₂
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]; rintro ⟨j, i⟩ hj1 hj2
    simp only [A₁, A₂, Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hj1 hj2
    omega
  have hA_card : A.card = q * k + min k s := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      Finset.card_singleton, Finset.card_range, Finset.card_range, Finset.card_range, one_mul]
  have hA_bound : ∀ p ∈ A, p.1 * d + p.2 < D ∧ p.2 < k := by
    rintro ⟨j, i⟩ hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · simp only [A₁, Finset.mem_product, Finset.mem_range] at hp1
      have h1 : (j + 1) * d ≤ q * d := Nat.mul_le_mul_right d hp1.1
      rw [Nat.succ_mul] at h1
      have hid : i < d := lt_of_lt_of_le hp1.2 hk_le
      exact ⟨by dsimp only; omega, hp1.2⟩
    · simp only [A₂, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
        lt_min_iff] at hp2
      exact ⟨by dsimp only; rw [hp2.1]; omega, hp2.2.1⟩
  let polyOf : A → F[X] := fun p ↦ X ^ p.1.2 * u ^ p.1.1
  have hpoly_ne : ∀ p : A, polyOf p ≠ 0 := fun p ↦
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ hu_ne)
  have hpoly_deg : ∀ p : A, (polyOf p).natDegree = p.1.1 * d + p.1.2 := fun p ↦ by
    dsimp only [polyOf]
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ hu_ne),
      Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, add_comm]
  have hpoly_inj : Function.Injective fun p : A ↦ (polyOf p).natDegree := by
    intro p₁ p₂ h; dsimp only at h; rw [hpoly_deg p₁, hpoly_deg p₂] at h
    have hi1 : p₁.1.2 < d := lt_of_lt_of_le (hA_bound p₁.1 p₁.2).2 hk_le
    have hi2 : p₂.1.2 < d := lt_of_lt_of_le (hA_bound p₂.1 p₂.2).2 hk_le
    have hj_eq : p₁.1.1 = p₂.1.1 := by
      have hdiv := congrArg (· / d) h
      rw [mul_comm p₁.1.1 d, mul_comm p₂.1.1 d, Nat.mul_add_div hu, Nat.mul_add_div hu,
        Nat.div_eq_of_lt hi1, Nat.div_eq_of_lt hi2] at hdiv
      omega
    have hi_eq : p₁.1.2 = p₂.1.2 := by rw [hj_eq] at h; omega
    exact Subtype.ext (Prod.ext hj_eq hi_eq)
  have hpoly_mem : ∀ p : A, polyOf p ∈ singleBaseMessageSubspace u r D := fun p ↦ by
    obtain ⟨hdeg, hik⟩ := hA_bound p.1 p.2
    refine ⟨?_, ?_⟩
    · rw [Polynomial.degree_eq_natDegree (hpoly_ne p), hpoly_deg p]
      exact Nat.cast_lt.mpr hdeg
    · dsimp only [polyOf]
      rw [baseDegree_mul_u_pow hu, baseDegree_eq_degree_of_degree_lt hu]
      · rw [Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr hik
      · rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hu_ne]
        exact Nat.cast_lt.mpr (lt_of_lt_of_le hik hk_le)
  let U := singleBaseMessageSubspace u r D
  let b : A → U := fun p ↦ ⟨polyOf p, hpoly_mem p⟩
  have hb_ind : LinearIndependent F b :=
    (LinearMap.linearIndependent_iff U.subtype (Submodule.ker_subtype U)).mp
      (linearIndependent_of_natDegree_inj hpoly_ne hpoly_inj)
  have hU_le : U ≤ Polynomial.degreeLT F D := fun _ hf ↦ Polynomial.mem_degreeLT.mpr hf.1
  have : Module.Finite F (Polynomial.degreeLT F D) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F D).symm
  have : Module.Finite F U := Module.Finite.of_injective (U.inclusion hU_le)
    (Submodule.inclusion_injective hU_le)
  have hcard_le : (A.card : ℝ) ≤ (Module.finrank F U : ℝ) := by
    exact_mod_cast (by rw [← Fintype.card_coe]; exact hb_ind.fintype_card_le_finrank)
  refine le_trans ?_ hcard_le
  rw [hA_card]
  have hDr_le : (D : ℝ) * r ≤ ((q * k + min k s : ℕ) : ℝ) := by
    have hk_real : r * (d : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have hD_cast : (D : ℝ) = (q : ℝ) * (d : ℝ) + (s : ℝ) := by exact_mod_cast hqd.symm
    by_cases hks : k ≤ s
    · rw [min_eq_left hks, Nat.cast_add, Nat.cast_mul, ← add_one_mul]
      have hD_lt : (D : ℝ) < ((q : ℝ) + 1) * (d : ℝ) := by
        rw [hD_cast]
        have hs_real : (s : ℝ) < (d : ℝ) := by exact_mod_cast hs_lt
        linarith
      calc (D : ℝ) * r ≤ (((q : ℝ) + 1) * (d : ℝ)) * r :=
            mul_le_mul_of_nonneg_right hD_lt.le hr0
        _ = ((q : ℝ) + 1) * (r * (d : ℝ)) := by ring
        _ ≤ ((q : ℝ) + 1) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hk_real (by positivity)
    · rw [min_eq_right (le_of_not_ge hks), Nat.cast_add, Nat.cast_mul, hD_cast]
      have hsr : (s : ℝ) * r ≤ (s : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg s) hr1
      have hqr : (q : ℝ) * (d : ℝ) * r ≤ (q : ℝ) * (k : ℝ) := by
        rw [mul_assoc, mul_comm (d : ℝ) r]
        exact mul_le_mul_of_nonneg_left hk_real (Nat.cast_nonneg q)
      linarith
  exact hDr_le

/-- Remark 2.5 (Section 2.3): for non-constant `g, h : F[X]`, `r ≤ 1`, and any
`D : ℕ`, writing `W_{r, D} = U ⊓ V` inside `Polynomial.degreeLT F D` gives
`(2 * r - 1) * D ≤ dim_F(W_{r, D})` (sharpening `(2 * r - 1) * D - 2 ≤ dim_F(W_{r, D})`). -/
theorem finrank_messageSpace_ge_counting {g h : F[X]} (hg : 0 < g.natDegree)
    (hh : 0 < h.natDegree) {r : ℝ} (hr1 : r ≤ 1) (D : ℕ) :
    (2 * r - 1) * (D : ℝ) ≤ (Module.finrank F (messageSpace g h r D) : ℝ) := by
  by_cases hr0 : 0 ≤ r
  · let U := singleBaseMessageSubspace g r D
    let V := singleBaseMessageSubspace h r D
    have hW_eq : messageSpace g h r D = U ⊓ V := by
      ext f; simp only [U, V, singleBaseMessageSubspace, Submodule.mem_inf, Submodule.mem_mk,
        AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, mem_messageSpace]; tauto
    have hU_le : U ≤ Polynomial.degreeLT F D := fun _ hf ↦ Polynomial.mem_degreeLT.mpr hf.1
    have hV_le : V ≤ Polynomial.degreeLT F D := fun _ hf ↦ Polynomial.mem_degreeLT.mpr hf.1
    have hsup_le : U ⊔ V ≤ Polynomial.degreeLT F D := sup_le hU_le hV_le
    have : Module.Finite F (Polynomial.degreeLT F D) :=
      Module.Finite.equiv (Polynomial.degreeLTEquiv F D).symm
    have : Module.Finite F U :=
      Module.Finite.of_injective (U.inclusion hU_le) (Submodule.inclusion_injective hU_le)
    have : Module.Finite F V :=
      Module.Finite.of_injective (V.inclusion hV_le) (Submodule.inclusion_injective hV_le)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U V
    have hsup_dim : Module.finrank F ↥(U ⊔ V) ≤ D := by
      calc Module.finrank F ↥(U ⊔ V)
          ≤ Module.finrank F (Polynomial.degreeLT F D) := Submodule.finrank_mono hsup_le
        _ = Module.finrank F (Fin D → F) := (Polynomial.degreeLTEquiv F D).finrank_eq
        _ = D := Module.finrank_fin_fun F
    have hU_dim := finrank_singleBaseMessageSubspace_ge hg hr0 hr1 D
    have hV_dim := finrank_singleBaseMessageSubspace_ge hh hr0 hr1 D
    have hsum_real : (Module.finrank F ↥(U ⊔ V) : ℝ) +
        (Module.finrank F ↥(U ⊓ V) : ℝ) =
        (Module.finrank F U : ℝ) + (Module.finrank F V : ℝ) := by exact_mod_cast hadd
    have hsup_real : (Module.finrank F ↥(U ⊔ V) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hsup_dim
    rw [hW_eq]; linarith
  · push Not at hr0
    have hnonneg : (0 : ℝ) ≤ (Module.finrank F (messageSpace g h r D) : ℝ) := Nat.cast_nonneg _
    nlinarith [Nat.cast_nonneg (α := ℝ) D]

/-- Corollary of Remark 2.5 (Section 2.3): for `D ≤ (orbit A α).card`, the
global rate of `evalCode A α g h r D` satisfies
`(2 * r - 1) * D / n ≤ dim_F(evalCode A α g h r D) / n` (nontrivial when `r > 1 / 2`). -/
theorem rate_evalCode_ge_counting [Fintype F] (A : Subgroup (F ≃ᵃ[F] F)) (α : F)
    {g h : F[X]} (hg : 0 < g.natDegree) (hh : 0 < h.natDegree) {r : ℝ} (hr1 : r ≤ 1)
    {D : ℕ} (hD : D ≤ (orbit A α).card) :
    (2 * r - 1) * (D : ℝ) / ((orbit A α).card : ℝ) ≤
      (Module.finrank F (evalCode A α g h r D) : ℝ) / ((orbit A α).card : ℝ) := by
  rw [finrank_evalCode A α g h r hD]
  exact div_le_div_of_nonneg_right (finrank_messageSpace_ge_counting hg hh hr1 D)
    (Nat.cast_nonneg _)

end MessageSpaceAndCode

/-! ### Sections 2.4 & 2.5: Local RS Codes, Coset Graph $\mathsf{B}(G, H)$, and Tanner View -/

section LocalCodesAndCosetGraph

variable {F : Type*} [Field F]

/-- The point `(k * φ)(α) ∈ orbit A α` indexing the `k`-th coordinate of right coset `K φ`. -/
noncomputable def cosetPoint [Fintype F] {A K : Subgroup (F ≃ᵃ[F] F)} (hKA : K ≤ A)
    (α : F) (φ : A) (k : K) : orbit A α :=
  ⟨(k.1 * φ.1) α, mem_orbit.mpr ⟨k.1 * φ.1, A.mul_mem (hKA k.2) φ.2, rfl⟩⟩

/-- Underlying field element of `cosetPoint hKA α φ k`. -/
@[simp]
theorem coe_cosetPoint [Fintype F] {A K : Subgroup (F ≃ᵃ[F] F)} (hKA : K ≤ A)
    (α : F) (φ : A) (k : K) : (cosetPoint hKA α φ k : F) = (k.1 * φ.1) α := (rfl)

/-- When `α` has trivial stabilizer in `A`, `k : K ↦ (k * φ)(α)` is injective. -/
theorem injective_coe_cosetPoint [Fintype F] {A K : Subgroup (F ≃ᵃ[F] F)}
    {α : F} (hα : ∀ ψ ∈ A, ψ α = α → ψ = 1) (hKA : K ≤ A) (φ : A) :
    Function.Injective fun k : K ↦ (cosetPoint hKA α φ k : F) := by
  intro k₁ k₂ h; simp only [coe_cosetPoint] at h
  have h1 : k₁.1 * φ.1 = k₂.1 * φ.1 := by
    have hfix : ((k₂.1 * φ.1)⁻¹ * (k₁.1 * φ.1)) α = α := by
      change (k₂.1 * φ.1).symm ((k₁.1 * φ.1) α) = α; rw [h]
      exact (k₂.1 * φ.1).symm_apply_apply α
    have hmem : (k₂.1 * φ.1)⁻¹ * (k₁.1 * φ.1) ∈ A :=
      A.mul_mem (A.inv_mem (A.mul_mem (hKA k₂.2) φ.2)) (A.mul_mem (hKA k₁.2) φ.2)
    calc k₁.1 * φ.1 = (k₂.1 * φ.1) * ((k₂.1 * φ.1)⁻¹ * (k₁.1 * φ.1)) :=
          (mul_inv_cancel_left _ _).symm
      _ = (k₂.1 * φ.1) * 1 := by rw [hα _ hmem hfix]
      _ = k₂.1 * φ.1 := mul_one _
  exact Subtype.ext (mul_right_cancel h1)

/-- Restriction of `c : orbit A α → F` to right coset `K φ` (`k : K ↦ c ((k * φ)(α))`). -/
noncomputable def cosetRestrict [Fintype F] {A K : Subgroup (F ≃ᵃ[F] F)} (hKA : K ≤ A)
    (α : F) (φ : A) (c : orbit A α → F) : K → F := fun k ↦ c (cosetPoint hKA α φ k)

/-- Defining formula for `cosetRestrict`. -/
theorem cosetRestrict_def [Fintype F] {A K : Subgroup (F ≃ᵃ[F] F)} (hKA : K ≤ A)
    (α : F) (φ : A) (c : orbit A α → F) :
    cosetRestrict hKA α φ c = fun k ↦ c (cosetPoint hKA α φ k) := (rfl)

/-- Pointwise evaluation of `cosetRestrict`. -/
@[simp]
theorem cosetRestrict_apply [Fintype F] {A K : Subgroup (F ≃ᵃ[F] F)} (hKA : K ≤ A)
    (α : F) (φ : A) (c : orbit A α → F) (k : K) :
    cosetRestrict hKA α φ c k = c (cosetPoint hKA α φ k) := (rfl)

private lemma degree_C_mul_le_self (a : F) (p : F[X]) : (Polynomial.C a * p).degree ≤ p.degree :=
  le_trans (Polynomial.degree_mul_le (Polynomial.C a) p) (add_le_of_nonpos_left degree_C_le)

private lemma eval_finset_sum_poly (s : Finset ℕ) (g : ℕ → F[X]) (x : F) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := by
  simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom x) g s

private lemma coeff_finset_sum_poly (s : Finset ℕ) (g : ℕ → F[X]) (m : ℕ) :
    (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := map_sum (Polynomial.lcoeff F m) g s

private lemma eval_baseLinearCombination {K : Subgroup (F ≃ᵃ[F] F)} {u f : F[X]}
    (hu_inv : IsInvariantPoly K u) {N : ℕ} (hf_exp : ∑ i ∈ Finset.range N,
      baseExpansion u f i * u ^ i = f) (α : F) (φ : F ≃ᵃ[F] F) (k : K) :
    (∑ i ∈ Finset.range N, Polynomial.C ((u.eval (φ α)) ^ i) *
      baseExpansion u f i).eval ((k.1 * φ) α) = f.eval ((k.1 * φ) α) := by
  have hu_const : u.eval ((k.1 * φ) α) = u.eval (φ α) := hu_inv.eval_eq k.2 (φ α)
  calc (∑ i ∈ Finset.range N, Polynomial.C ((u.eval (φ α)) ^ i) *
        baseExpansion u f i).eval ((k.1 * φ) α)
      = ∑ i ∈ Finset.range N,
          (u.eval (φ α)) ^ i * (baseExpansion u f i).eval ((k.1 * φ) α) := by
        rw [eval_finset_sum_poly]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C]
    _ = ∑ i ∈ Finset.range N,
          (baseExpansion u f i).eval ((k.1 * φ) α) * (u.eval ((k.1 * φ) α)) ^ i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hu_const, mul_comm]
    _ = (∑ i ∈ Finset.range N, baseExpansion u f i * u ^ i).eval ((k.1 * φ) α) := by
        rw [eval_finset_sum_poly]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_pow]
    _ = f.eval ((k.1 * φ) α) := by rw [hf_exp]

/-- Section 2.4 (Local Reed–Solomon containment): if `u` is `K`-invariant with `0 < u.natDegree`
and `baseDegree u f < k_loc`, then the restriction of the evaluation of `f` to `K φ` lies in
`TauCeti.reedSolomonCode (fun k : K ↦ (k.1 * φ.1) α) k_loc`. -/
theorem cosetRestrict_mem_reedSolomonCode_of_invariant [Fintype F] {A K : Subgroup (F ≃ᵃ[F] F)}
    (hKA : K ≤ A) (α : F) (φ : A) {u f : F[X]} (hu_inv : IsInvariantPoly K u)
    (hu_deg : 0 < u.natDegree) {k_loc : ℕ} (hf_deg : baseDegree u f < (k_loc : WithBot ℕ))
    {c : orbit A α → F} (hc : ∀ x : orbit A α, f.eval x.1 = c x) :
    cosetRestrict hKA α φ c ∈ TauCeti.reedSolomonCode (fun k : K ↦ (k.1 * φ.1) α) k_loc := by
  let N : ℕ := f.natDegree + 1
  let p_loc : F[X] := ∑ i ∈ Finset.range N, Polynomial.C ((u.eval (φ.1 α)) ^ i) *
    baseExpansion u f i
  rw [TauCeti.mem_reedSolomonCode]; refine ⟨p_loc, ?_, fun k ↦ ?_⟩
  · rw [Polynomial.mem_degreeLT]; refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k_loc)).mpr fun i _ ↦ ?_
    exact lt_of_le_of_lt
      (le_trans (degree_C_mul_le_self _ _) (baseExpansion_degree_le_baseDegree hu_deg f i)) hf_deg
  · rw [eval_baseLinearCombination hu_inv (sum_baseExpansion_eq hu_deg f (le_refl _)) α φ.1 k,
      cosetRestrict_apply, ← hc (cosetPoint hKA α φ k), coe_cosetPoint]

/-- Left local Reed–Solomon constraint (Section 2.4): for `c ∈ evalCode A α g h r D` and
`φ : A`, `cosetRestrict hGA α φ c` lies in the local RS code of dim `⌈r * g.natDegree⌉`. -/
theorem cosetRestrict_mem_reedSolomonCode_left [Fintype F] {A G : Subgroup (F ≃ᵃ[F] F)}
    (hGA : G ≤ A) (α : F) {g h : F[X]} (hg_inv : IsInvariantPoly G g)
    (hg_deg : 0 < g.natDegree) (r : ℝ) (D : ℕ) {c : orbit A α → F}
    (hc : c ∈ evalCode A α g h r D) (φ : A) :
    cosetRestrict hGA α φ c ∈
      TauCeti.reedSolomonCode (fun k : G ↦ (k.1 * φ.1) α) (Nat.ceil (r * g.natDegree)) := by
  obtain ⟨f, hf, hfc⟩ := mem_evalCode.mp hc
  exact cosetRestrict_mem_reedSolomonCode_of_invariant hGA α φ hg_inv hg_deg hf.2.1 hfc

/-- Right local RS constraint (Section 2.4): for `c ∈ evalCode A α g h r D` and `φ : A`,
`cosetRestrict hHA α φ c` lies in the local RS code of dim `⌈r * h.natDegree⌉`. -/
theorem cosetRestrict_mem_reedSolomonCode_right [Fintype F] {A H : Subgroup (F ≃ᵃ[F] F)}
    (hHA : H ≤ A) (α : F) {g h : F[X]} (hh_inv : IsInvariantPoly H h)
    (hh_deg : 0 < h.natDegree) (r : ℝ) (D : ℕ) {c : orbit A α → F}
    (hc : c ∈ evalCode A α g h r D) (φ : A) :
    cosetRestrict hHA α φ c ∈
      TauCeti.reedSolomonCode (fun k : H ↦ (k.1 * φ.1) α) (Nat.ceil (r * h.natDegree)) := by
  obtain ⟨f, hf, hfc⟩ := mem_evalCode.mp hc
  exact cosetRestrict_mem_reedSolomonCode_of_invariant hHA α φ hh_inv hh_deg hf.2.2 hfc

/-- Type of right cosets `K \ A = {K * φ : φ ∈ A}` of a subgroup `K ≤ A`. -/
abbrev RightCosetSpace {A : Type*} [Group A] (K : Subgroup A) : Type _ :=
  Quotient (QuotientGroup.rightRel K)

/-- The bipartite coset incidence graph `B(G, H)` on `RightCosetSpace G ⊕ RightCosetSpace H`,
connecting `G φ` to `H φ` for each `φ : A` (Section 2.5). -/
def cosetGraph {A : Type*} [Group A] (G H : Subgroup A) :
    SimpleGraph (RightCosetSpace G ⊕ RightCosetSpace H) where
  Adj v w := match v, w with
    | Sum.inl u, Sum.inr z => ∃ φ : A, Quotient.mk (QuotientGroup.rightRel G) φ = u ∧
        Quotient.mk (QuotientGroup.rightRel H) φ = z
    | Sum.inr z, Sum.inl u => ∃ φ : A, Quotient.mk (QuotientGroup.rightRel G) φ = u ∧
        Quotient.mk (QuotientGroup.rightRel H) φ = z
    | Sum.inl _, Sum.inl _ => False | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun v w h ↦ by cases v <;> cases w <;> exact h⟩
  loopless := ⟨fun v ↦ by cases v <;> exact id⟩

/-- Defining adjacency relation of `cosetGraph G H`. -/
theorem cosetGraph_def {A : Type*} [Group A] (G H : Subgroup A) :
    (cosetGraph G H).Adj = fun v w ↦ match v, w with
      | Sum.inl u, Sum.inr z => ∃ φ : A, Quotient.mk (QuotientGroup.rightRel G) φ = u ∧
          Quotient.mk (QuotientGroup.rightRel H) φ = z
      | Sum.inr z, Sum.inl u => ∃ φ : A, Quotient.mk (QuotientGroup.rightRel G) φ = u ∧
          Quotient.mk (QuotientGroup.rightRel H) φ = z
      | Sum.inl _, Sum.inl _ => False | Sum.inr _, Sum.inr _ => False := (rfl)

/-- Adjacency between a left vertex `Sum.inl u` and a right vertex `Sum.inr z`. -/
@[simp]
theorem cosetGraph_adj_inl_inr {A : Type*} [Group A] (G H : Subgroup A)
    (u : RightCosetSpace G) (z : RightCosetSpace H) :
    (cosetGraph G H).Adj (Sum.inl u) (Sum.inr z) ↔
      ∃ φ : A, Quotient.mk (QuotientGroup.rightRel G) φ = u ∧
        Quotient.mk (QuotientGroup.rightRel H) φ = z := Iff.rfl

/-- Adjacency between a right vertex `Sum.inr z` and a left vertex `Sum.inl u`. -/
@[simp]
theorem cosetGraph_adj_inr_inl {A : Type*} [Group A] (G H : Subgroup A)
    (z : RightCosetSpace H) (u : RightCosetSpace G) :
    (cosetGraph G H).Adj (Sum.inr z) (Sum.inl u) ↔
      ∃ φ : A, Quotient.mk (QuotientGroup.rightRel G) φ = u ∧
        Quotient.mk (QuotientGroup.rightRel H) φ = z := Iff.rfl

/-- No edges between two left vertices in `cosetGraph G H`. -/
@[simp]
theorem cosetGraph_adj_inl_inl {A : Type*} [Group A] (G H : Subgroup A)
    (u₁ u₂ : RightCosetSpace G) : ¬ (cosetGraph G H).Adj (Sum.inl u₁) (Sum.inl u₂) := id

/-- No edges between two right vertices in `cosetGraph G H`. -/
@[simp]
theorem cosetGraph_adj_inr_inr {A : Type*} [Group A] (G H : Subgroup A)
    (z₁ z₂ : RightCosetSpace H) : ¬ (cosetGraph G H).Adj (Sum.inr z₁) (Sum.inr z₂) := id

/-- `cosetGraph G H` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_cosetGraph {A : Type*} [Group A] (G H : Subgroup A) :
    (cosetGraph G H).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, h⟩; cases h
  mem_of_adj {v w} hadj := by
    cases v <;> cases w
    · exact False.elim hadj
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact False.elim hadj

private lemma rightRel_sound_mul {A : Type*} [Group A] (K : Subgroup A) (k : K) (φ : A) :
    Quotient.mk (QuotientGroup.rightRel K) (k.1 * φ) =
      Quotient.mk (QuotientGroup.rightRel K) φ := by
  refine Quotient.sound ?_; change QuotientGroup.rightRel K (k.1 * φ) φ
  rw [QuotientGroup.rightRel_apply]
  have hinv : φ * (k.1 * φ)⁻¹ = k.1⁻¹ := by group
  rw [hinv]; exact K.inv_mem k.2

private lemma rightRel_mul_inv_mem {A : Type*} [Group A] {K : Subgroup A} {ψ φ : A}
    (h : Quotient.mk (QuotientGroup.rightRel K) ψ = Quotient.mk (QuotientGroup.rightRel K) φ) :
    ψ * φ⁻¹ ∈ K := by
  have h' : QuotientGroup.rightRel K ψ φ := Quotient.exact h
  rw [QuotientGroup.rightRel_apply] at h'
  have hinv : (φ * ψ⁻¹)⁻¹ = ψ * φ⁻¹ := by group
  rw [← hinv]; exact K.inv_mem h'

private lemma disjoint_coset_eq_of_eq {A : Type*} [Group A] {K L : Subgroup A}
    (hKL : Disjoint K L) {k : K} {ψ φ : A}
    (hK : Quotient.mk (QuotientGroup.rightRel K) ψ = Quotient.mk (QuotientGroup.rightRel K) φ)
    (hL : Quotient.mk (QuotientGroup.rightRel L) ψ =
      Quotient.mk (QuotientGroup.rightRel L) (k.1 * φ)) : ψ * φ⁻¹ = k.1 := by
  have hLrel : (k.1 * φ) * ψ⁻¹ ∈ L :=
    (QuotientGroup.rightRel_apply).mp (Quotient.exact hL : QuotientGroup.rightRel L ψ (k.1 * φ))
  have heq : k.1 * (ψ * φ⁻¹)⁻¹ = (k.1 * φ) * ψ⁻¹ := by group
  have hL' : k.1 * (ψ * φ⁻¹)⁻¹ ∈ L := by rwa [heq]
  have hK' : k.1 * (ψ * φ⁻¹)⁻¹ ∈ K := K.mul_mem k.2 (K.inv_mem (rightRel_mul_inv_mem hK))
  exact (mul_inv_eq_one.mp ((Subgroup.disjoint_def.mp hKL) hK' hL')).symm

/-- Remark (Section 2.5): the intersection of right cosets `G φ` and `H φ` in `A` is in bijection
with `↥(G ⊓ H)` (`k ↦ k * φ`), so `cosetGraph G H` has a unique edge `φ` between `G φ` and `H φ`
precisely when `Disjoint G H`. -/
def cosetInterEquiv {A : Type*} [Group A] (G H : Subgroup A) (φ : A) :
    ↥(G ⊓ H) ≃ { ψ : A //
      Quotient.mk (QuotientGroup.rightRel G) ψ = Quotient.mk (QuotientGroup.rightRel G) φ ∧
      Quotient.mk (QuotientGroup.rightRel H) ψ = Quotient.mk (QuotientGroup.rightRel H) φ } where
  toFun k := ⟨k.1 * φ, rightRel_sound_mul G ⟨k.1, k.2.1⟩ φ, rightRel_sound_mul H ⟨k.1, k.2.2⟩ φ⟩
  invFun ψ := ⟨ψ.1 * φ⁻¹, rightRel_mul_inv_mem ψ.2.1, rightRel_mul_inv_mem ψ.2.2⟩
  left_inv k := Subtype.ext (mul_inv_cancel_right k.1 φ)
  right_inv ψ := Subtype.ext (inv_mul_cancel_right ψ.1 φ)

/-- The intersection of right cosets `G φ` and `H φ` has cardinality `|G ⊓ H|`. -/
theorem card_cosetInter_eq_card_inf {A : Type*} [Group A] (G H : Subgroup A) (φ : A)
    [Fintype ↥(G ⊓ H)]
    [Fintype { ψ : A //
      Quotient.mk (QuotientGroup.rightRel G) ψ = Quotient.mk (QuotientGroup.rightRel G) φ ∧
      Quotient.mk (QuotientGroup.rightRel H) ψ = Quotient.mk (QuotientGroup.rightRel H) φ }] :
    Fintype.card { ψ : A //
      Quotient.mk (QuotientGroup.rightRel G) ψ = Quotient.mk (QuotientGroup.rightRel G) φ ∧
      Quotient.mk (QuotientGroup.rightRel H) ψ = Quotient.mk (QuotientGroup.rightRel H) φ } =
      Fintype.card ↥(G ⊓ H) :=
  (Fintype.card_congr (cosetInterEquiv G H φ)).symm

/-- Remark (Section 2.5): `cosetGraph G H` is a simple graph (every pair of adjacent cosets
`G φ` and `H φ` has a unique common edge in `A`) if and only if `Disjoint G H`. -/
theorem card_cosetInter_eq_one_iff_disjoint {A : Type*} [Group A] (G H : Subgroup A)
    [∀ φ : A, Fintype { ψ : A //
      Quotient.mk (QuotientGroup.rightRel G) ψ = Quotient.mk (QuotientGroup.rightRel G) φ ∧
      Quotient.mk (QuotientGroup.rightRel H) ψ = Quotient.mk (QuotientGroup.rightRel H) φ }] :
    (∀ φ : A, Fintype.card { ψ : A //
      Quotient.mk (QuotientGroup.rightRel G) ψ = Quotient.mk (QuotientGroup.rightRel G) φ ∧
      Quotient.mk (QuotientGroup.rightRel H) ψ = Quotient.mk (QuotientGroup.rightRel H) φ } = 1) ↔
      Disjoint G H := by
  let _ : Fintype ↥(G ⊓ H) := Fintype.ofEquiv _ (cosetInterEquiv G H 1).symm
  constructor
  · intro h
    have hcard : Fintype.card ↥(G ⊓ H) = 1 :=
      (card_cosetInter_eq_card_inf G H 1).symm.trans (h 1)
    have : Subsingleton ↥(G ⊓ H) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ ⟨1, (G ⊓ H).one_mem⟩)
  · intro hGH φ
    rw [card_cosetInter_eq_card_inf]
    have hbot : G ⊓ H = ⊥ := disjoint_iff.mp hGH
    exact Fintype.card_eq_one_iff.mpr
      ⟨⟨1, (G ⊓ H).one_mem⟩,
        fun x ↦ Subtype.ext ((Subgroup.eq_bot_iff_forall _).mp hbot x.1 x.2)⟩

private lemma exists_rep_of_adj_inl {A : Type*} [Group A] {G H : Subgroup A} {φ : A}
    (w : (cosetGraph G H).neighborSet (Sum.inl (Quotient.mk (QuotientGroup.rightRel G) φ))) :
    ∃ ψ : A, Quotient.mk (QuotientGroup.rightRel G) ψ =
      Quotient.mk (QuotientGroup.rightRel G) φ ∧
      Sum.inr (Quotient.mk (QuotientGroup.rightRel H) ψ) = w.1 := by
  cases hw : w.1 with
  | inl u => have hadj := w.2; rw [SimpleGraph.mem_neighborSet, hw] at hadj; exact False.elim hadj
  | inr z =>
    have hadj := w.2; rw [SimpleGraph.mem_neighborSet, hw, cosetGraph_adj_inl_inr] at hadj
    obtain ⟨ψ, hG, hH⟩ := hadj; exact ⟨ψ, hG, by rw [hH]⟩

private noncomputable def cosetLeftRep {A : Type*} [Group A] {G H : Subgroup A} {φ : A}
    (w : (cosetGraph G H).neighborSet (Sum.inl (Quotient.mk (QuotientGroup.rightRel G) φ))) : A :=
  Classical.choose (exists_rep_of_adj_inl w)

/-- When `Disjoint G H`, the neighborhood of left vertex `G φ` is in bijection with `G`. -/
noncomputable def cosetGraphLeftNeighborEquiv {A : Type*} [Group A] {G H : Subgroup A}
    (hGH : Disjoint G H) (φ : A) :
    G ≃ (cosetGraph G H).neighborSet (Sum.inl (Quotient.mk (QuotientGroup.rightRel G) φ)) where
  toFun g := ⟨Sum.inr (Quotient.mk (QuotientGroup.rightRel H) (g.1 * φ)),
    ⟨g.1 * φ, rightRel_sound_mul G g φ, rfl⟩⟩
  invFun w := ⟨cosetLeftRep w * φ⁻¹,
    rightRel_mul_inv_mem (Classical.choose_spec (exists_rep_of_adj_inl w)).1⟩
  left_inv g := by
    ext; dsimp only
    let w : (cosetGraph G H).neighborSet (Sum.inl (Quotient.mk (QuotientGroup.rightRel G) φ)) :=
      ⟨Sum.inr (Quotient.mk (QuotientGroup.rightRel H) (g.1 * φ)),
        ⟨g.1 * φ, rightRel_sound_mul G g φ, rfl⟩⟩
    have hsp := Classical.choose_spec (exists_rep_of_adj_inl w)
    exact disjoint_coset_eq_of_eq hGH hsp.1 (Sum.inr.inj hsp.2)
  right_inv w := by
    ext1; dsimp only; rw [inv_mul_cancel_right]
    exact (Classical.choose_spec (exists_rep_of_adj_inl w)).2

private lemma exists_rep_of_adj_inr {A : Type*} [Group A] {G H : Subgroup A} {φ : A}
    (w : (cosetGraph G H).neighborSet (Sum.inr (Quotient.mk (QuotientGroup.rightRel H) φ))) :
    ∃ ψ : A, Quotient.mk (QuotientGroup.rightRel H) ψ =
      Quotient.mk (QuotientGroup.rightRel H) φ ∧
      Sum.inl (Quotient.mk (QuotientGroup.rightRel G) ψ) = w.1 := by
  cases hw : w.1 with
  | inr z => have hadj := w.2; rw [SimpleGraph.mem_neighborSet, hw] at hadj; exact False.elim hadj
  | inl u =>
    have hadj := w.2; rw [SimpleGraph.mem_neighborSet, hw, cosetGraph_adj_inr_inl] at hadj
    obtain ⟨ψ, hG, hH⟩ := hadj; exact ⟨ψ, hH, by rw [hG]⟩

private noncomputable def cosetRightRep {A : Type*} [Group A] {G H : Subgroup A} {φ : A}
    (w : (cosetGraph G H).neighborSet (Sum.inr (Quotient.mk (QuotientGroup.rightRel H) φ))) : A :=
  Classical.choose (exists_rep_of_adj_inr w)

/-- When `Disjoint G H`, the neighborhood of right vertex `H φ` is in bijection with `H`. -/
noncomputable def cosetGraphRightNeighborEquiv {A : Type*} [Group A] {G H : Subgroup A}
    (hGH : Disjoint G H) (φ : A) :
    H ≃ (cosetGraph G H).neighborSet (Sum.inr (Quotient.mk (QuotientGroup.rightRel H) φ)) where
  toFun h := ⟨Sum.inl (Quotient.mk (QuotientGroup.rightRel G) (h.1 * φ)),
    ⟨h.1 * φ, rfl, rightRel_sound_mul H h φ⟩⟩
  invFun w := ⟨cosetRightRep w * φ⁻¹,
    rightRel_mul_inv_mem (Classical.choose_spec (exists_rep_of_adj_inr w)).1⟩
  left_inv h := by
    ext; dsimp only
    let w : (cosetGraph G H).neighborSet (Sum.inr (Quotient.mk (QuotientGroup.rightRel H) φ)) :=
      ⟨Sum.inl (Quotient.mk (QuotientGroup.rightRel G) (h.1 * φ)),
        ⟨h.1 * φ, rfl, rightRel_sound_mul H h φ⟩⟩
    have hsp := Classical.choose_spec (exists_rep_of_adj_inr w)
    exact disjoint_coset_eq_of_eq hGH.symm hsp.1 (Sum.inl.inj hsp.2)
  right_inv w := by
    ext1; dsimp only; rw [inv_mul_cancel_right]
    exact (Classical.choose_spec (exists_rep_of_adj_inr w)).2

/-- Left regularity of `cosetGraph G H` when `Disjoint G H`: every left vertex has degree `|G|`. -/
theorem degree_cosetGraph_inl {A : Type*} [Group A] {G H : Subgroup A} [Fintype G]
    (hGH : Disjoint G H) (u : RightCosetSpace G)
    [Fintype ((cosetGraph G H).neighborSet (Sum.inl u))] :
    (cosetGraph G H).degree (Sum.inl u) = Fintype.card G := by
  obtain ⟨φ, rfl⟩ := Quotient.exists_rep u; rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr (cosetGraphLeftNeighborEquiv hGH φ)).symm

/-- Right regularity of `cosetGraph G H` when `Disjoint G H`: every right vertex has
degree `|H|`. -/
theorem degree_cosetGraph_inr {A : Type*} [Group A] {G H : Subgroup A} [Fintype H]
    (hGH : Disjoint G H) (z : RightCosetSpace H)
    [Fintype ((cosetGraph G H).neighborSet (Sum.inr z))] :
    (cosetGraph G H).degree (Sum.inr z) = Fintype.card H := by
  obtain ⟨φ, rfl⟩ := Quotient.exists_rep z; rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr (cosetGraphRightNeighborEquiv hGH φ)).symm

private lemma baseExpansion_eq_zero_of_natDegree_lt_mul {u : F[X]} (hu : 0 < u.natDegree) :
    ∀ (i : ℕ) {f : F[X]}, f.natDegree < i * u.natDegree → baseExpansion u f i = 0
  | 0, f, hlt => (Nat.not_lt_zero f.natDegree (by omega)).elim
  | i + 1, f, hlt => by
    by_cases hf0 : f = 0
    · simp [hf0]
    · rw [baseExpansion_def_succ]
      let m := u * C u.leadingCoeff⁻¹; have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
      have hm_monic : m.Monic := by
        rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hu_ne)]
      have hm_deg : m.natDegree = u.natDegree := by
        rw [Polynomial.natDegree_mul_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hu_ne))]
      by_cases hfu : f.natDegree < u.natDegree
      · have hq0 : f /ₘ m = 0 := (Polynomial.divByMonic_eq_zero_iff hm_monic).2 (by
          rw [Polynomial.degree_eq_natDegree hf0,
            Polynomial.degree_eq_natDegree hm_monic.ne_zero, hm_deg]
          exact Nat.cast_lt.mpr hfu)
        simp [m, hq0]
      · have hq_deg : (C u.leadingCoeff⁻¹ * (f /ₘ m)).natDegree < i * u.natDegree := by
          have h1 : (C u.leadingCoeff⁻¹ * (f /ₘ m)).natDegree ≤ (f /ₘ m).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
          have h2 : (f /ₘ m).natDegree = f.natDegree - u.natDegree := by
            rw [Polynomial.natDegree_divByMonic f hm_monic, hm_deg]
          have hmul : (i + 1) * u.natDegree = i * u.natDegree + u.natDegree := Nat.succ_mul i _
          omega
        exact baseExpansion_eq_zero_of_natDegree_lt_mul hu i hq_deg

private lemma card_le_card_image_eval_mul_natDegree
    {A : Subgroup (F ≃ᵃ[F] F)} [Fintype A] [DecidableEq F] {α : F}
    (hα : ∀ ψ ∈ A, ψ α = α → ψ = 1) {u : F[X]} (hu : 0 < u.natDegree) :
    Fintype.card A ≤ (Finset.univ.image fun φ : A ↦ u.eval (φ.1 α)).card * u.natDegree := by
  let S : Finset F := Finset.univ.image fun φ : A ↦ u.eval (φ.1 α)
  have hpart : Fintype.card A =
      ∑ lam ∈ S, (Finset.univ.filter fun φ : A ↦ u.eval (φ.1 α) = lam).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun φ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ φ)
  have hinj_α : Function.Injective fun φ : A ↦ φ.1 α := by
    intro φ₁ φ₂ h; dsimp only at h; ext1
    have hfix : (φ₂.1⁻¹ * φ₁.1) α = α := by
      change φ₂.1.symm (φ₁.1 α) = α; rw [h]; exact φ₂.1.symm_apply_apply α
    have hinv1 := hα _ (A.mul_mem (A.inv_mem φ₂.2) φ₁.2) hfix
    calc φ₁.1 = φ₂.1 * (φ₂.1⁻¹ * φ₁.1) := (mul_inv_cancel_left _ _).symm
      _ = φ₂.1 * 1 := by rw [hinv1]
      _ = φ₂.1 := mul_one _
  have hfiber : ∀ lam ∈ S,
      (Finset.univ.filter fun φ : A ↦ u.eval (φ.1 α) = lam).card ≤ u.natDegree := by
    intro lam _; let F_lam := Finset.univ.filter fun φ : A ↦ u.eval (φ.1 α) = lam
    have hu_sub_ne : u - Polynomial.C lam ≠ 0 := by
      intro h0; have hdeg0 : (u - Polynomial.C lam).natDegree = 0 := by simp [h0]
      rw [Polynomial.natDegree_sub_C] at hdeg0; omega
    have himg : F_lam.image (fun φ : A ↦ φ.1 α) ⊆ (u - Polynomial.C lam).roots.toFinset := by
      intro x hx; obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hx
      simp only [F_lam, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hu_sub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_C, hφ, sub_self]
    calc F_lam.card = (F_lam.image fun φ : A ↦ φ.1 α).card :=
          (Finset.card_image_of_injective _ hinj_α).symm
      _ ≤ (u - Polynomial.C lam).roots.toFinset.card := Finset.card_le_card himg
      _ ≤ Multiset.card (u - Polynomial.C lam).roots := Multiset.toFinset_card_le _
      _ ≤ (u - Polynomial.C lam).natDegree := Polynomial.card_roots' _
      _ = u.natDegree := Polynomial.natDegree_sub_C
  calc Fintype.card A
      = ∑ lam ∈ S, (Finset.univ.filter fun φ : A ↦ u.eval (φ.1 α) = lam).card := hpart
    _ ≤ ∑ _ ∈ S, u.natDegree := Finset.sum_le_sum hfiber
    _ = S.card * u.natDegree := by simp

private lemma baseDegree_lt_of_cosetRestrict [Fintype F]
    {A K : Subgroup (F ≃ᵃ[F] F)} [Fintype A] [Fintype K]
    {α : F} (hα : ∀ ψ ∈ A, ψ α = α → ψ = 1) (hKA : K ≤ A)
    {u f : F[X]} (hu_inv : IsInvariantPoly K u) (hu_pos : 0 < u.natDegree)
    (hu_le : u.natDegree ≤ Fintype.card K) (hf_deg : f.degree < (Fintype.card A : WithBot ℕ))
    {c : orbit A α → F} (hc : ∀ x : orbit A α, f.eval x.1 = c x) {k_loc : ℕ}
    (hloc : ∀ φ : A, cosetRestrict hKA α φ c ∈
      TauCeti.reedSolomonCode (fun k : K ↦ (k.1 * φ.1) α) k_loc) :
    baseDegree u f < (k_loc : WithBot ℕ) := by
  classical
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hk_ge : Fintype.card K ≤ k_loc
  · refine lt_of_lt_of_le (baseDegree_lt_degree hu_pos f) ?_
    rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at hu_pos)]
    exact Nat.cast_le.mpr (hu_le.trans hk_ge)
  · have hk_lt : k_loc < Fintype.card K := Nat.lt_of_not_ge hk_ge
    let d : ℕ := u.natDegree; let M : ℕ := f.natDegree / d + 1
    let S : Finset F := Finset.univ.image fun φ : A ↦ u.eval (φ.1 α)
    have hc_zero : ∀ i, M ≤ i → baseExpansion u f i = 0 := fun i hi ↦
      baseExpansion_eq_zero_of_natDegree_lt_mul hu_pos i
        ((Nat.div_lt_iff_lt_mul hu_pos).mp (by dsimp only [M, d] at hi; omega))
    have hM_le_S : M ≤ S.card := by
      have hfnat : f.natDegree < Fintype.card A :=
        (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf_deg
      have hA_le : Fintype.card A ≤ S.card * d := card_le_card_image_eval_mul_natDegree hα hu_pos
      have hmul_le : (f.natDegree / d) * d ≤ f.natDegree := Nat.div_mul_le_self _ _
      have hlt_S : f.natDegree / d < S.card := Nat.lt_of_mul_lt_mul_right (a := d) (by omega)
      omega
    have hf_sum_M : ∑ i ∈ Finset.range M, baseExpansion u f i * u ^ i = f := by
      let N := max (f.natDegree + 1) M
      have hN : ∑ i ∈ Finset.range N, baseExpansion u f i * u ^ i = f :=
        sum_baseExpansion_eq (N := N) hu_pos f (le_max_left (f.natDegree + 1) M)
      exact (Finset.sum_subset (Finset.range_mono (le_max_right (f.natDegree + 1) M))
        fun i _ hi ↦ by rw [Finset.mem_range, not_lt] at hi; rw [hc_zero i hi, zero_mul]).trans hN
    have hq_deg : ∀ φ : A, (∑ i ∈ Finset.range M,
        Polynomial.C ((u.eval (φ.1 α)) ^ i) * baseExpansion u f i).degree <
        (k_loc : WithBot ℕ) := by
      intro φ
      let q_φ : F[X] := ∑ i ∈ Finset.range M, Polynomial.C ((u.eval (φ.1 α)) ^ i) *
        baseExpansion u f i
      obtain ⟨p_φ, hp_deg, hp_eval⟩ := TauCeti.mem_reedSolomonCode.mp (hloc φ)
      rw [Polynomial.mem_degreeLT] at hp_deg
      have hqp_eq : q_φ = p_φ := by
        rw [← sub_eq_zero]
        refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ
          (injective_coe_cosetPoint hα hKA φ).injOn ?_ ?_
        · rw [Finset.card_univ]
          refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
            (max_lt ?_ (hp_deg.trans (Nat.cast_lt.mpr hk_lt)))
          refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
          refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (Fintype.card K))).mpr fun i _ ↦ ?_
          refine lt_of_lt_of_le (lt_of_le_of_lt (degree_C_mul_le_self _ _)
            (baseExpansion_degree_lt hu_pos f i)) ?_
          rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at hu_pos)]
          exact Nat.cast_le.mpr hu_le
        · intro k _
          rw [Polynomial.eval_sub, coe_cosetPoint,
            eval_baseLinearCombination hu_inv hf_sum_M α φ.1 k, hp_eval k, cosetRestrict_apply,
            ← hc (cosetPoint hKA α φ k), coe_cosetPoint, sub_self]
      change q_φ.degree < (k_loc : WithBot ℕ); rw [hqp_eq]; exact hp_deg
    rw [baseDegree_lt_nat_iff hu_pos f k_loc]; intro i; by_cases hiM : M ≤ i
    · simp [hc_zero i hiM]
    · have hi_lt : i < M := Nat.lt_of_not_ge hiM
      refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm ↦ ?_
      let P : F[X] := ∑ j ∈ Finset.range M, Polynomial.C ((baseExpansion u f j).coeff m) * X ^ j
      have hP_zero : P = 0 := by
        refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero S ?_ ?_
        · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
          refine (Finset.sup_lt_iff (WithBot.bot_lt_coe S.card)).mpr fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j _)
            (Nat.cast_lt.mpr (lt_of_lt_of_le hj hM_le_S))
        · intro lam hlam; obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hlam
          have hcoeff0 : (∑ j ∈ Finset.range M, Polynomial.C ((u.eval (φ.1 α)) ^ j) *
              baseExpansion u f j).coeff m = 0 :=
            (Polynomial.degree_lt_iff_coeff_zero _ _).mp (hq_deg φ) m hm
          calc P.eval (u.eval (φ.1 α))
              = ∑ j ∈ Finset.range M,
                  (baseExpansion u f j).coeff m * (u.eval (φ.1 α)) ^ j := by
                rw [eval_finset_sum_poly]
                exact Finset.sum_congr rfl fun j _ ↦ by
                  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
                    Polynomial.eval_X]
            _ = ∑ j ∈ Finset.range M,
                  (Polynomial.C ((u.eval (φ.1 α)) ^ j) * baseExpansion u f j).coeff m :=
                Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_C_mul, mul_comm]
            _ = (∑ j ∈ Finset.range M, Polynomial.C ((u.eval (φ.1 α)) ^ j) *
                  baseExpansion u f j).coeff m := by rw [coeff_finset_sum_poly]
            _ = 0 := hcoeff0
      have hPi : P.coeff i = 0 := by simp [hP_zero]
      dsimp only [P] at hPi; rw [coeff_finset_sum_poly] at hPi
      simpa [Finset.mem_range.mpr hi_lt] using hPi

/-- Section 2.5 (Tanner code characterization for `D = |A|`): when `D = Fintype.card A`, a word
`c : orbit A α → F` belongs to `evalCode A α g h r (Fintype.card A)` iff its restriction to every
left coset `G φ` lies in the left local RS code of dim `⌈r * g.natDegree⌉` and its restriction
to every right coset `H φ` lies in the right local RS code of dim `⌈r * h.natDegree⌉`. -/
theorem mem_evalCode_card_iff_tanner [Fintype F]
    {A G H : Subgroup (F ≃ᵃ[F] F)} [Fintype A] [Fintype G] [Fintype H]
    {α : F} (hα : ∀ ψ ∈ A, ψ α = α → ψ = 1) (hGA : G ≤ A) (hHA : H ≤ A)
    {g h : F[X]} (hg_inv : IsInvariantPoly G g) (hg_pos : 0 < g.natDegree)
    (hg_le : g.natDegree ≤ Fintype.card G)
    (hh_inv : IsInvariantPoly H h) (hh_pos : 0 < h.natDegree)
    (hh_le : h.natDegree ≤ Fintype.card H)
    (r : ℝ) (c : orbit A α → F) :
    c ∈ evalCode A α g h r (Fintype.card A) ↔
      (∀ φ : A, cosetRestrict hGA α φ c ∈
        TauCeti.reedSolomonCode (fun k : G ↦ (k.1 * φ.1) α) (Nat.ceil (r * g.natDegree))) ∧
      (∀ φ : A, cosetRestrict hHA α φ c ∈
        TauCeti.reedSolomonCode (fun k : H ↦ (k.1 * φ.1) α) (Nat.ceil (r * h.natDegree))) := by
  refine ⟨fun hc ↦ ⟨cosetRestrict_mem_reedSolomonCode_left hGA α hg_inv hg_pos r _ hc,
    cosetRestrict_mem_reedSolomonCode_right hHA α hh_inv hh_pos r _ hc⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  have hrs_top : TauCeti.reedSolomonCode (Subtype.val : orbit A α → F) (Fintype.card A) = ⊤ :=
    TauCeti.reedSolomonCode_eq_top_of_card_le Subtype.val_injective (by simp [card_orbit hα])
  have hc_rs : c ∈ TauCeti.reedSolomonCode (Subtype.val : orbit A α → F) (Fintype.card A) := by
    rw [hrs_top]; exact Submodule.mem_top
  obtain ⟨f, hf_deg, hfc⟩ := TauCeti.mem_reedSolomonCode.mp hc_rs
  rw [Polynomial.mem_degreeLT] at hf_deg; rw [mem_evalCode]
  exact ⟨f, ⟨hf_deg, baseDegree_lt_of_cosetRestrict hα hGA hg_inv hg_pos hg_le hf_deg hfc hL,
    baseDegree_lt_of_cosetRestrict hα hHA hh_inv hh_pos hh_le hf_deg hfc hR⟩, hfc⟩

end LocalCodesAndCosetGraph

end Papers.arxiv_2603_24788

end
