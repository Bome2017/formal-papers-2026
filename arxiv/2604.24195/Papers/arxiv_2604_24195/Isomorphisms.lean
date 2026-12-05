module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Trélat, Matteo Pouillat, "ZFLean: a
   framework for set-level mathematics in Lean", arXiv:2604.24195,
   https://arxiv.org/abs/2604.24195. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24195.Relations

/-!
# Set-Level Embeddings, Isomorphisms, Cantor–Schröder–Bernstein, and Currying

This module formalizes Section 4.2 (`subsec:iso`: embeddings, isomorphisms, and the
Cantor–Schröder–Bernstein theorem) and Section 5.1 (the currying isomorphism case study) of
Vincent Trélat and Matteo Pouillat, "ZFLean: a framework for set-level mathematics in Lean"
(`arXiv:2604.24195`).

## Main definitions

* `Papers.arxiv_2604_24195.IsEmbeddable`: set-level embeddability $A \hookrightarrow^{\mathsf{z}}
  B$.
* `Papers.arxiv_2604_24195.IsIso`: set-level isomorphism $A \cong^{\mathsf{z}} B$.
* `Papers.arxiv_2604_24195.curryFun`, `uncurryFun`, `curry`, `uncurry`: set-level currying and
  uncurrying functions between $C^{A \times B}$ and $(C^B)^A$ (Section 5.1 Definition).

## Main results

* `Papers.arxiv_2604_24195.isIso_equivalence`: set-level isomorphism is an equivalence relation.
* `Papers.arxiv_2604_24195.isIso_of_biembedding`: Cantor–Schröder–Bernstein theorem inside
  `ZFSet` (Section 4.2 Theorem), proved internally via the iterative chain of stable elements.
* `Papers.arxiv_2604_24195.isIso_of_two_sided_inverse`: two-sided inverse criterion for
  set-level isomorphisms (Section 5.1).
* `Papers.arxiv_2604_24195.isFunc_curry`, `isFunc_uncurry`: totality of `curry` and `uncurry`.
* `Papers.arxiv_2604_24195.curry_comp_uncurry`, `uncurry_comp_curry`: mutual inverse identities
  (`lem:curry-uncurry-inverse`).
* `Papers.arxiv_2604_24195.isIso_curry`: currying isomorphism
  $C^{A \times B} \cong^{\mathsf{z}} (C^B)^A$ (`thm:isIso_curry`).
-/

public section

namespace Papers.arxiv_2604_24195

open scoped ZFSet

universe u

/-! ### Embeddings and Isomorphisms (`subsec:iso`) -/

/-- Set-level embeddability $A \hookrightarrow^{\mathsf{z}} B$: existence of an injective total
function from `A` to `B` (Section 4.2 Definition). -/
def IsEmbeddable (A B : ZFSet.{u}) : Prop :=
  ∃ f : ZFSet.{u}, IsInjective A B f

/-- Set-level isomorphism $A \cong^{\mathsf{z}} B$: existence of a bijective total function from
`A` to `B` (Section 4.2 Definition). -/
def IsIso (A B : ZFSet.{u}) : Prop :=
  ∃ f : ZFSet.{u}, IsBijective A B f

/-- Reflexivity of `IsIso`. -/
theorem isIso_refl (A : ZFSet.{u}) : IsIso A A :=
  ⟨relId A, isBijective_relId A⟩

/-- Symmetry of `IsIso`. -/
theorem isIso_symm {A B : ZFSet.{u}} (h : IsIso A B) : IsIso B A := by
  obtain ⟨f, hf⟩ := h
  exact ⟨relConverse A B f, isBijective_relConverse hf⟩

/-- Transitivity of `IsIso`. -/
theorem isIso_trans {A B C : ZFSet.{u}} (hAB : IsIso A B) (hBC : IsIso B C) : IsIso A C := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBC
  exact ⟨relComp A B C g f, isBijective_relComp hg hf⟩

/-- Set-level isomorphism is an equivalence relation on `ZFSet` (Section 4.2). -/
theorem isIso_equivalence : Equivalence (@IsIso.{u}) :=
  ⟨isIso_refl, fun h ↦ isIso_symm h, fun h₁ h₂ ↦ isIso_trans h₁ h₂⟩

/-- Two-sided inverse criterion for set-level isomorphism (`isIso_of_two_sided_inverse`,
Section 5.1). -/
theorem isIso_of_two_sided_inverse {A B f g : ZFSet.{u}}
    (hf : A.IsFunc B f) (hg : B.IsFunc A g)
    (left_inv : relComp A B A g f = relId A)
    (right_inv : relComp B A B f g = relId B) : IsIso A B := by
  refine ⟨f, IsBijective.mk (IsInjective.mk hf fun x₁ hx₁ x₂ hx₂ y hy h₁ h₂ ↦ ?_)
    (IsSurjective.mk hf fun y hy ↦ ?_)⟩
  · obtain ⟨a, hya, _⟩ := hg.2 y hy
    have haA : a ∈ A := (ZFSet.pair_mem_prod.mp (hg.1 hya)).2
    have h₁' : x₁.pair a ∈ relId A := by
      rw [← left_inv]
      exact pair_mem_relComp_iff.mpr ⟨hx₁, haA, y, hy, h₁, hya⟩
    have h₂' : x₂.pair a ∈ relId A := by
      rw [← left_inv]
      exact pair_mem_relComp_iff.mpr ⟨hx₂, haA, y, hy, h₂, hya⟩
    exact (pair_mem_relId_iff.mp h₁').2.trans (pair_mem_relId_iff.mp h₂').2.symm
  · have hyy : y.pair y ∈ relComp B A B f g := by
      rw [right_inv]
      exact pair_mem_relId_iff.mpr ⟨hy, rfl⟩
    obtain ⟨_, _, x, hxA, _, hxy⟩ := pair_mem_relComp_iff.mp hyy
    exact ⟨x, hxA, hxy⟩

/-! ### Cantor–Schröder–Bernstein Theorem (`isIso_of_biembedding`, Section 4.2) -/

/-- The converse of an injective function `g : B → A` is a partial function from `A` to `B`. -/
private theorem isPFunc_converse_of_injective {A B g : ZFSet.{u}} (hg : IsInjective B A g) :
    IsPFunc (relConverse B A g) A B :=
  IsPFunc.mk subset_prod_inv fun _ ha _ hb₁ _ hb₂ h₁ h₂ ↦
    hg.inj hb₁ hb₂ ha (pair_mem_relConverse_iff.mp h₁).2.2
      (pair_mem_relConverse_iff.mp h₂).2.2

/-- Iterative chain of sets $C_0 = A \setminus \mathrm{Range}(g)$ and
$C_{n+1} = g[f[C_n]]$ used in the Cantor–Schröder–Bernstein construction. -/
private def csbChain (A B f g : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => A \ relRange B A g
  | n + 1 => relImage A g (relImage B f (csbChain A B f g n))

/-- Every level of `csbChain` is a subset of `A`. -/
private theorem csbChain_subset (A B f g : ZFSet.{u}) : ∀ n : ℕ, csbChain A B f g n ⊆ A
  | 0 => fun _ hx ↦ (ZFSet.mem_sdiff.mp hx).1
  | _ + 1 => relImage_subset

/-- Cantor–Schröder–Bernstein theorem in `ZFSet` (`isIso_of_biembedding`, Section 4.2 Theorem):
if $A \hookrightarrow^{\mathsf{z}} B$ and $B \hookrightarrow^{\mathsf{z}} A$, then
$A \cong^{\mathsf{z}} B$. -/
theorem isIso_of_biembedding {A B : ZFSet.{u}}
    (h : IsEmbeddable A B) (h' : IsEmbeddable B A) : IsIso A B := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  -- Step 1: Form the union `S = ⋃ n, C_n` of the stable-element chain.
  let S : ZFSet.{u} := ZFSet.iUnion (csbChain A B f g)
  have hS_sub : S ⊆ A := by
    intro x hx
    obtain ⟨n, hxn⟩ := ZFSet.mem_iUnion.mp hx
    exact csbChain_subset A B f g n hxn
  have hdiff_sub : A \ relRange B A g ⊆ S := fun x hx ↦
    ZFSet.mem_iUnion.mpr ⟨0, hx⟩
  have hgf_sub : relImage A g (relImage B f S) ⊆ S := by
    intro a ha
    obtain ⟨haA, y, hyf, hya⟩ := mem_relImage_iff.mp ha
    obtain ⟨hyB, x, hxS, hxy⟩ := mem_relImage_iff.mp hyf
    obtain ⟨n, hxn⟩ := ZFSet.mem_iUnion.mp hxS
    refine ZFSet.mem_iUnion.mpr ⟨n + 1, ?_⟩
    exact mem_relImage_iff.mpr ⟨haA, y, mem_relImage_iff.mpr ⟨hyB, x, hxn, hxy⟩, hya⟩
  have hS_inter_range : ∀ a ∈ S, a ∈ relRange B A g → a ∈ relImage A g (relImage B f S) := by
    intro a haS haR
    obtain ⟨n, han⟩ := ZFSet.mem_iUnion.mp haS
    cases n with
    | zero =>
      exact ((ZFSet.mem_sdiff.mp han).2 haR).elim
    | succ k =>
      obtain ⟨haA, y, hyf, hya⟩ := mem_relImage_iff.mp han
      obtain ⟨hyB, x, hxk, hxy⟩ := mem_relImage_iff.mp hyf
      exact mem_relImage_iff.mpr
        ⟨haA, y, mem_relImage_iff.mpr ⟨hyB, x, ZFSet.mem_iUnion.mpr ⟨k, hxk⟩, hxy⟩, hya⟩
  -- Step 2: Define the piecewise bijection `hFun` agreeing with `f` on `S` and `g⁻¹` on `A \ S`.
  have hg_inv_pf : IsPFunc (relConverse B A g) A B := isPFunc_converse_of_injective hg
  have hdom_ginv : relDom A B (relConverse B A g) = relRange B A g := relDom_relConverse B A g
  let e : ZFSet.{u} → ZFSet.{u} := fun x ↦
    let _ : Decidable (x ∈ S) := Classical.propDecidable _
    if x ∈ S then
      let _ : Decidable (x ∈ A) := Classical.propDecidable _
      if hxA : x ∈ A then
        (fapply (isPFunc_of_isFunc hf.isFunc) ⟨x, (relDom_of_isFunc hf.isFunc).symm ▸ hxA⟩).1
      else ∅
    else
      let _ : Decidable (x ∈ relRange B A g) := Classical.propDecidable _
      if hxR : x ∈ relRange B A g then
        (fapply hg_inv_pf ⟨x, hdom_ginv.symm ▸ hxR⟩).1
      else ∅
  have he_S : ∀ x ∈ S, x.pair (e x) ∈ f ∧ e x ∈ B := by
    intro x hxS
    have hxA : x ∈ A := hS_sub hxS
    have hex : e x = (fapply (isPFunc_of_isFunc hf.isFunc)
        ⟨x, (relDom_of_isFunc hf.isFunc).symm ▸ hxA⟩).1 := by
      dsimp only [e]
      simp only [hxS, hxA, ↓reduceIte, ↓reduceDIte]
    rw [hex]
    exact ⟨fapply_mem (isPFunc_of_isFunc hf.isFunc) _, (fapply (isPFunc_of_isFunc hf.isFunc) _).2⟩
  have he_notS : ∀ x, x ∈ A → x ∉ S → (e x).pair x ∈ g ∧ e x ∈ B := by
    intro x hxA hxS
    have hxR : x ∈ relRange B A g := by
      by_contra hnotR
      exact hxS (hdiff_sub (ZFSet.mem_sdiff.mpr ⟨hxA, hnotR⟩))
    have hex : e x = (fapply hg_inv_pf ⟨x, hdom_ginv.symm ▸ hxR⟩).1 := by
      dsimp only [e]
      simp only [hxS, hxR, ↓reduceIte, ↓reduceDIte]
    rw [hex]
    have hmem := fapply_mem hg_inv_pf ⟨x, hdom_ginv.symm ▸ hxR⟩
    exact ⟨(pair_mem_relConverse_iff.mp hmem).2.2, (fapply hg_inv_pf _).2⟩
  have he_closed : ∀ x ∈ A, e x ∈ B := by
    intro x hxA
    by_cases hxS : x ∈ S
    · exact (he_S x hxS).2
    · exact (he_notS x hxA hxS).2
  let hFun : ZFSet.{u} := zlambda A B e
  have hh_func : A.IsFunc B hFun := isFunc_zlambda he_closed
  -- Step 3: Verify injectivity and surjectivity of `hFun`.
  refine ⟨hFun, IsBijective.mk (IsInjective.mk hh_func fun x₁ hx₁ x₂ hx₂ y hy h₁ h₂ ↦ ?_)
    (IsSurjective.mk hh_func fun y hy ↦ ?_)⟩
  · have hy₁ : y = e x₁ := (lambda_spec.mp h₁).2.2
    have hy₂ : y = e x₂ := (lambda_spec.mp h₂).2.2
    by_cases h1S : x₁ ∈ S <;> by_cases h2S : x₂ ∈ S
    · exact hf.inj hx₁ hx₂ hy (hy₁ ▸ (he_S x₁ h1S).1) (hy₂ ▸ (he_S x₂ h2S).1)
    · exfalso
      have hy_im : y ∈ relImage B f S :=
        mem_relImage_iff.mpr ⟨hy, x₁, h1S, hy₁ ▸ (he_S x₁ h1S).1⟩
      have hx₂S : x₂ ∈ S :=
        hgf_sub (mem_relImage_iff.mpr ⟨hx₂, y, hy_im, hy₂ ▸ (he_notS x₂ hx₂ h2S).1⟩)
      exact h2S hx₂S
    · exfalso
      have hy_im : y ∈ relImage B f S :=
        mem_relImage_iff.mpr ⟨hy, x₂, h2S, hy₂ ▸ (he_S x₂ h2S).1⟩
      have hx₁S : x₁ ∈ S :=
        hgf_sub (mem_relImage_iff.mpr ⟨hx₁, y, hy_im, hy₁ ▸ (he_notS x₁ hx₁ h1S).1⟩)
      exact h1S hx₁S
    · have hpf_g := isPFunc_of_isFunc hg.isFunc
      exact hpf_g.unique hy hx₁ hx₂ (hy₁ ▸ (he_notS x₁ hx₁ h1S).1) (hy₂ ▸ (he_notS x₂ hx₂ h2S).1)
  · by_cases hy_im : y ∈ relImage B f S
    · obtain ⟨_, x, hxS, hxy⟩ := mem_relImage_iff.mp hy_im
      have hxA : x ∈ A := hS_sub hxS
      have hpf_f := isPFunc_of_isFunc hf.isFunc
      have hey : y = e x := hpf_f.unique hxA hy (he_S x hxS).2 hxy (he_S x hxS).1
      exact ⟨x, hxA, lambda_spec.mpr ⟨hxA, hy, hey⟩⟩
    · obtain ⟨x, hyx, _⟩ := hg.isFunc.2 y hy
      have hxA : x ∈ A := (ZFSet.pair_mem_prod.mp (hg.isFunc.1 hyx)).2
      have hx_notS : x ∉ S := by
        intro hxS
        have hxR : x ∈ relRange B A g := mem_relRange_iff.mpr ⟨hxA, y, hy, hyx⟩
        obtain ⟨_, y', hy'im, hy'x⟩ := mem_relImage_iff.mp (hS_inter_range x hxS hxR)
        have hy'B : y' ∈ B := relImage_subset hy'im
        have hy_eq : y = y' := hg.inj hy hy'B hxA hyx hy'x
        exact hy_im (hy_eq ▸ hy'im)
      have hey : y = e x :=
        hg.inj hy (he_notS x hxA hx_notS).2 hxA hyx (he_notS x hxA hx_notS).1
      exact ⟨x, hxA, lambda_spec.mpr ⟨hxA, hy, hey⟩⟩

/-! ### Case Study: Currying Isomorphism (`thm:isIso_curry`, `lem:curry-uncurry-inverse`) -/

/-- Inner currying map $\mathcal{C}(f) \in (C^B)^A$ for $f \in C^{A \times B}$ (Section 5.1
Definition). -/
noncomputable def curryFun (A B C f : ZFSet.{u}) : ZFSet.{u} :=
  zlambda A (B.funs C) fun a ↦
    zlambda B C fun b ↦
      let _ : Decidable (IsPFunc f (A.prod B) C ∧ a.pair b ∈ relDom (A.prod B) C f) :=
        Classical.propDecidable _
      if h : IsPFunc f (A.prod B) C ∧ a.pair b ∈ relDom (A.prod B) C f then
        (fapply h.1 ⟨a.pair b, h.2⟩).1
      else ∅

/-- Inner uncurrying map $\mathcal{U}(f) \in C^{A \times B}$ for $f \in (C^B)^A$ (Section 5.1
Definition). -/
noncomputable def uncurryFun (A B C f : ZFSet.{u}) : ZFSet.{u} :=
  zlambda (A.prod B) C fun p ↦
    let _ : Decidable (IsPFunc f A (B.funs C) ∧ fst p ∈ relDom A (B.funs C) f) :=
      Classical.propDecidable _
    if h₁ : IsPFunc f A (B.funs C) ∧ fst p ∈ relDom A (B.funs C) f then
      let fa := (fapply h₁.1 ⟨fst p, h₁.2⟩).1
      let _ : Decidable (IsPFunc fa B C ∧ snd p ∈ relDom B C fa) :=
        Classical.propDecidable _
      if h₂ : IsPFunc fa B C ∧ snd p ∈ relDom B C fa then
        (fapply h₂.1 ⟨snd p, h₂.2⟩).1
      else ∅
    else ∅

/-- Set-level currying function $\mathsf{curry}^{\mathsf{z}} : C^{A \times B} \to (C^B)^A$
(Section 5.1 Definition). -/
noncomputable def curry (A B C : ZFSet.{u}) : ZFSet.{u} :=
  zlambda ((A.prod B).funs C) (A.funs (B.funs C)) (curryFun A B C)

/-- Set-level uncurrying function $\mathsf{uncurry}^{\mathsf{z}} : (C^B)^A \to C^{A \times B}$
(Section 5.1 Definition). -/
noncomputable def uncurry (A B C : ZFSet.{u}) : ZFSet.{u} :=
  zlambda (A.funs (B.funs C)) ((A.prod B).funs C) (uncurryFun A B C)

/-- Closure lemma: for $f \in C^{A \times B}$, $\mathcal{C}(f) \in (C^B)^A$. -/
theorem curryFun_mem_funs {A B C f : ZFSet.{u}} (hf : f ∈ (A.prod B).funs C) :
    curryFun A B C f ∈ A.funs (B.funs C) := by
  have hff : (A.prod B).IsFunc C f := ZFSet.mem_funs.mp hf
  have hpf : IsPFunc f (A.prod B) C := isPFunc_of_isFunc hff
  apply zlambda_mem_funs
  intro a ha
  apply zlambda_mem_funs
  intro b hb
  have hab : a.pair b ∈ relDom (A.prod B) C f := by
    rw [relDom_of_isFunc hff]
    exact ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩
  have hcond : IsPFunc f (A.prod B) C ∧ a.pair b ∈ relDom (A.prod B) C f := ⟨hpf, hab⟩
  simp only [hcond]
  exact (fapply hpf ⟨a.pair b, hab⟩).2

/-- Closure lemma: for $f \in (C^B)^A$, $\mathcal{U}(f) \in C^{A \times B}$. -/
theorem uncurryFun_mem_funs {A B C f : ZFSet.{u}} (hf : f ∈ A.funs (B.funs C)) :
    uncurryFun A B C f ∈ (A.prod B).funs C := by
  have hff : A.IsFunc (B.funs C) f := ZFSet.mem_funs.mp hf
  have hpf : IsPFunc f A (B.funs C) := isPFunc_of_isFunc hff
  apply zlambda_mem_funs
  intro p hp
  have ha : fst p ∈ A := fst_mem_of_mem_prod hp
  have hb : snd p ∈ B := snd_mem_of_mem_prod hp
  have hdom1 : fst p ∈ relDom A (B.funs C) f := (relDom_of_isFunc hff).symm ▸ ha
  have hc1 : IsPFunc f A (B.funs C) ∧ fst p ∈ relDom A (B.funs C) f := ⟨hpf, hdom1⟩
  simp only [hc1]
  have hfa : B.IsFunc C (fapply hpf ⟨fst p, hdom1⟩).1 :=
    ZFSet.mem_funs.mp (fapply hpf ⟨fst p, hdom1⟩).2
  have hfa_pf : IsPFunc (fapply hpf ⟨fst p, hdom1⟩).1 B C := isPFunc_of_isFunc hfa
  have hdom2 : snd p ∈ relDom B C (fapply hpf ⟨fst p, hdom1⟩).1 :=
    (relDom_of_isFunc hfa).symm ▸ hb
  have hc2 : IsPFunc (fapply hpf ⟨fst p, hdom1⟩).1 B C ∧
      snd p ∈ relDom B C (fapply hpf ⟨fst p, hdom1⟩).1 := ⟨hfa_pf, hdom2⟩
  simp only [hc2]
  exact (fapply hfa_pf ⟨snd p, hdom2⟩).2

/-- Totality of `curry`: $\mathsf{IsFunc}(C^{A \times B}, (C^B)^A, \mathsf{curry}^{\mathsf{z}})$
(Section 5.1 Definition). -/
theorem isFunc_curry (A B C : ZFSet.{u}) :
    ((A.prod B).funs C).IsFunc (A.funs (B.funs C)) (curry A B C) :=
  isFunc_zlambda fun _ hf ↦ curryFun_mem_funs hf

/-- Totality of `uncurry`: $\mathsf{IsFunc}((C^B)^A, C^{A \times B}, \mathsf{uncurry}^{\mathsf{z}})$
(Section 5.1 Definition). -/
theorem isFunc_uncurry (A B C : ZFSet.{u}) :
    (A.funs (B.funs C)).IsFunc ((A.prod B).funs C) (uncurry A B C) :=
  isFunc_zlambda fun _ hf ↦ uncurryFun_mem_funs hf

/-- Pointwise evaluation of $\mathcal{C}(f)$ at `a ∈ A` and `b ∈ B`. -/
private theorem curryFun_eval {A B C f a b : ZFSet.{u}}
    (hf : f ∈ (A.prod B).funs C) (ha : a ∈ A) (hb : b ∈ B) :
    let hcf : A.IsFunc (B.funs C) (curryFun A B C f) := ZFSet.mem_funs.mp (curryFun_mem_funs hf)
    let fa := fapply (isPFunc_of_isFunc hcf) ⟨a, (relDom_of_isFunc hcf).symm ▸ ha⟩
    let hfa : B.IsFunc C fa.1 := ZFSet.mem_funs.mp fa.2
    let hff : (A.prod B).IsFunc C f := ZFSet.mem_funs.mp hf
    (fapply (isPFunc_of_isFunc hfa) ⟨b, (relDom_of_isFunc hfa).symm ▸ hb⟩).1 =
    (fapply (isPFunc_of_isFunc hff)
      ⟨a.pair b, (relDom_of_isFunc hff).symm ▸ ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩).1 := by
  intro hcf fa hfa hff
  have hpf : IsPFunc f (A.prod B) C := isPFunc_of_isFunc hff
  have hfa_eq : fa.1 = zlambda B C fun b' ↦
      let _ : Decidable (IsPFunc f (A.prod B) C ∧ a.pair b' ∈ relDom (A.prod B) C f) :=
        Classical.propDecidable _
      if h : IsPFunc f (A.prod B) C ∧ a.pair b' ∈ relDom (A.prod B) C f then
        (fapply h.1 ⟨a.pair b', h.2⟩).1
      else ∅ := by
    have hmem : a.pair fa.1 ∈ curryFun A B C f := fapply_mem (isPFunc_of_isFunc hcf) _
    exact (lambda_spec.mp hmem).2.2
  set y := (fapply (isPFunc_of_isFunc hfa) ⟨b, (relDom_of_isFunc hfa).symm ▸ hb⟩).1
  have hpair_mem : b.pair y ∈ fa.1 := fapply_mem (isPFunc_of_isFunc hfa) _
  rw [hfa_eq] at hpair_mem
  have hval := (lambda_spec.mp hpair_mem).2.2
  have hab : a.pair b ∈ relDom (A.prod B) C f :=
    (relDom_of_isFunc hff).symm ▸ ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩
  have hc : IsPFunc f (A.prod B) C ∧ a.pair b ∈ relDom (A.prod B) C f := ⟨hpf, hab⟩
  split_ifs at hval
  exact hval

/-- Pointwise evaluation of $\mathcal{U}(f)$ at `a.pair b ∈ A × B`. -/
private theorem uncurryFun_eval {A B C f a b : ZFSet.{u}}
    (hf : f ∈ A.funs (B.funs C)) (ha : a ∈ A) (hb : b ∈ B) :
    let huf : (A.prod B).IsFunc C (uncurryFun A B C f) :=
      ZFSet.mem_funs.mp (uncurryFun_mem_funs hf)
    let hff : A.IsFunc (B.funs C) f := ZFSet.mem_funs.mp hf
    let fa := fapply (isPFunc_of_isFunc hff) ⟨a, (relDom_of_isFunc hff).symm ▸ ha⟩
    let hfa : B.IsFunc C fa.1 := ZFSet.mem_funs.mp fa.2
    (fapply (isPFunc_of_isFunc huf)
      ⟨a.pair b, (relDom_of_isFunc huf).symm ▸ ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩).1 =
    (fapply (isPFunc_of_isFunc hfa) ⟨b, (relDom_of_isFunc hfa).symm ▸ hb⟩).1 := by
  intro huf hff fa hfa
  set y := (fapply (isPFunc_of_isFunc huf)
    ⟨a.pair b, (relDom_of_isFunc huf).symm ▸ ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩).1
  have hpair_mem : (a.pair b).pair y ∈ uncurryFun A B C f :=
    fapply_mem (isPFunc_of_isFunc huf) _
  have hval := (lambda_spec.mp hpair_mem).2.2
  have hpf : IsPFunc f A (B.funs C) := isPFunc_of_isFunc hff
  have hdom1 : fst (a.pair b) ∈ relDom A (B.funs C) f := by
    rw [fst_pair]
    exact (relDom_of_isFunc hff).symm ▸ ha
  have hc1 : IsPFunc f A (B.funs C) ∧ fst (a.pair b) ∈ relDom A (B.funs C) f := ⟨hpf, hdom1⟩
  have hfa_eq : (fapply hc1.1 ⟨fst (a.pair b), hc1.2⟩).1 = fa.1 :=
    congrArg Subtype.val (fapply_congr hc1.1 (isPFunc_of_isFunc hff) hc1.2 _ (fst_pair a b))
  have hc2 : IsPFunc (fapply hc1.1 ⟨fst (a.pair b), hc1.2⟩).1 B C ∧
      snd (a.pair b) ∈ relDom B C (fapply hc1.1 ⟨fst (a.pair b), hc1.2⟩).1 := by
    rw [hfa_eq, snd_pair]
    exact ⟨isPFunc_of_isFunc hfa, (relDom_of_isFunc hfa).symm ▸ hb⟩
  split_ifs at hval
  dsimp only at hval
  split_ifs at hval with h₂
  · have hmem2 : (snd (a.pair b)).pair y ∈ (fapply hc1.1 ⟨fst (a.pair b), hc1.2⟩).1 := by
      rw [hval]
      exact fapply_mem hc2.1 ⟨snd (a.pair b), hc2.2⟩
    rw [snd_pair, hfa_eq] at hmem2
    exact (fapply_eq_of_pair_mem (isPFunc_of_isFunc hfa) _ hmem2).symm
  · exact (h₂ hc2).elim

/-- First inverse identity (`lem:curry-uncurry-inverse`, Part 1):
$\mathsf{curry}^{\mathsf{z}} \circ^{\mathsf{z}} \mathsf{uncurry}^{\mathsf{z}} =
\mathds{1}_{(C^B)^A}$. -/
theorem curry_comp_uncurry (A B C : ZFSet.{u}) :
    relComp (A.funs (B.funs C)) ((A.prod B).funs C) (A.funs (B.funs C))
      (curry A B C) (uncurry A B C) =
    relId (A.funs (B.funs C)) := by
  have hc := isFunc_curry A B C
  have hu := isFunc_uncurry A B C
  rw [isFunc_ext_iff (isFunc_relComp hc hu) (isFunc_relId _)]
  intro f hf
  rw [fapply_relId hf, fapply_relComp hc hu hf]
  apply Subtype.ext
  -- Evaluate `uncurry` and `curry` by β-reduction (`fapply_lambda`).
  have hun : (fapply (isPFunc_of_isFunc hu) ⟨f, (relDom_of_isFunc hu).symm ▸ hf⟩).1 =
      uncurryFun A B C f :=
    fapply_eq_of_pair_mem (isPFunc_of_isFunc hu) _
      (lambda_spec.mpr ⟨hf, uncurryFun_mem_funs hf, rfl⟩)
  have huf : uncurryFun A B C f ∈ (A.prod B).funs C := uncurryFun_mem_funs hf
  have hcu : (fapply (isPFunc_of_isFunc hc)
      ⟨(fapply (isPFunc_of_isFunc hu) ⟨f, (relDom_of_isFunc hu).symm ▸ hf⟩).1,
        (relDom_of_isFunc hc).symm ▸
          (fapply (isPFunc_of_isFunc hu) ⟨f, (relDom_of_isFunc hu).symm ▸ hf⟩).2⟩).1 =
      curryFun A B C (uncurryFun A B C f) := by
    apply fapply_eq_of_pair_mem
    rw [hun]
    exact lambda_spec.mpr ⟨huf, curryFun_mem_funs huf, rfl⟩
  rw [hcu]
  -- Reduce `curryFun (uncurryFun f) = f` by function extensionality twice.
  have hcf : A.IsFunc (B.funs C) (curryFun A B C (uncurryFun A B C f)) :=
    ZFSet.mem_funs.mp (curryFun_mem_funs huf)
  have hff : A.IsFunc (B.funs C) f := ZFSet.mem_funs.mp hf
  rw [isFunc_ext_iff hcf hff]
  intro a ha
  apply Subtype.ext
  have hfa1 : B.IsFunc C
      (fapply (isPFunc_of_isFunc hcf) ⟨a, (relDom_of_isFunc hcf).symm ▸ ha⟩).1 :=
    ZFSet.mem_funs.mp (fapply (isPFunc_of_isFunc hcf) _).2
  have hfa2 : B.IsFunc C
      (fapply (isPFunc_of_isFunc hff) ⟨a, (relDom_of_isFunc hff).symm ▸ ha⟩).1 :=
    ZFSet.mem_funs.mp (fapply (isPFunc_of_isFunc hff) _).2
  rw [isFunc_ext_iff hfa1 hfa2]
  intro b hb
  apply Subtype.ext
  rw [curryFun_eval huf ha hb, uncurryFun_eval hf ha hb]

/-- Second inverse identity (`lem:curry-uncurry-inverse`, Part 2):
$\mathsf{uncurry}^{\mathsf{z}} \circ^{\mathsf{z}} \mathsf{curry}^{\mathsf{z}} =
\mathds{1}_{C^{A \times B}}$. -/
theorem uncurry_comp_curry (A B C : ZFSet.{u}) :
    relComp ((A.prod B).funs C) (A.funs (B.funs C)) ((A.prod B).funs C)
      (uncurry A B C) (curry A B C) =
    relId ((A.prod B).funs C) := by
  have hc := isFunc_curry A B C
  have hu := isFunc_uncurry A B C
  rw [isFunc_ext_iff (isFunc_relComp hu hc) (isFunc_relId _)]
  intro f hf
  rw [fapply_relId hf, fapply_relComp hu hc hf]
  apply Subtype.ext
  have hcur : (fapply (isPFunc_of_isFunc hc) ⟨f, (relDom_of_isFunc hc).symm ▸ hf⟩).1 =
      curryFun A B C f :=
    fapply_eq_of_pair_mem (isPFunc_of_isFunc hc) _
      (lambda_spec.mpr ⟨hf, curryFun_mem_funs hf, rfl⟩)
  have hcf : curryFun A B C f ∈ A.funs (B.funs C) := curryFun_mem_funs hf
  have huc : (fapply (isPFunc_of_isFunc hu)
      ⟨(fapply (isPFunc_of_isFunc hc) ⟨f, (relDom_of_isFunc hc).symm ▸ hf⟩).1,
        (relDom_of_isFunc hu).symm ▸
          (fapply (isPFunc_of_isFunc hc) ⟨f, (relDom_of_isFunc hc).symm ▸ hf⟩).2⟩).1 =
      uncurryFun A B C (curryFun A B C f) := by
    apply fapply_eq_of_pair_mem
    rw [hcur]
    exact lambda_spec.mpr ⟨hcf, uncurryFun_mem_funs hcf, rfl⟩
  rw [huc]
  have huf : (A.prod B).IsFunc C (uncurryFun A B C (curryFun A B C f)) :=
    ZFSet.mem_funs.mp (uncurryFun_mem_funs hcf)
  have hff : (A.prod B).IsFunc C f := ZFSet.mem_funs.mp hf
  rw [isFunc_ext_iff huf hff]
  intro p hp
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hp
  apply Subtype.ext
  rw [uncurryFun_eval hcf ha hb, curryFun_eval hf ha hb]

/-- Currying isomorphism (`thm:isIso_curry`): for any sets $A, B, C$,
$C^{A \times B} \cong^{\mathsf{z}} (C^B)^A$. -/
theorem isIso_curry (A B C : ZFSet.{u}) :
    IsIso ((A.prod B).funs C) (A.funs (B.funs C)) :=
  isIso_of_two_sided_inverse (isFunc_curry A B C) (isFunc_uncurry A B C)
    (uncurry_comp_curry A B C) (curry_comp_uncurry A B C)

/-! ### Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate witness that `IsEmbeddable` and `IsIso` are jointly inhabited on distinct
two-element ZFC sets: $\{\varnothing, \{\varnothing\}\} \cong^{\mathsf{z}}
\{\{\varnothing\}, \{\{\varnothing\}\}\}$. -/
theorem nondegenerate_csb_witness :
    ∃ (A B : ZFSet.{u}), A ≠ B ∧ A.Nonempty ∧ B.Nonempty ∧
      IsEmbeddable A B ∧ IsEmbeddable B A ∧ IsIso A B := by
  let A : ZFSet.{u} := {(∅ : ZFSet.{u}), ({∅} : ZFSet.{u})}
  let B : ZFSet.{u} := {({∅} : ZFSet.{u}), ({{∅}} : ZFSet.{u})}
  have hne_01 : (∅ : ZFSet.{u}) ≠ {∅} := by
    intro h
    have hmem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hmem
    exact ZFSet.notMem_empty ∅ hmem
  have hAB_ne : A ≠ B := by
    intro h
    have h0B : (∅ : ZFSet.{u}) ∈ B := h ▸ ZFSet.mem_pair.mpr (Or.inl rfl)
    rcases ZFSet.mem_pair.mp h0B with h01 | h02
    · exact hne_01 h01
    · have hmem : ({∅} : ZFSet.{u}) ∈ ({{∅}} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
      rw [← h02] at hmem
      exact ZFSet.notMem_empty {∅} hmem
  have hf_cl : ∀ x ∈ A, ({x} : ZFSet.{u}) ∈ B := by
    intro x hx
    rcases ZFSet.mem_pair.mp hx with rfl | rfl
    · exact ZFSet.mem_pair.mpr (Or.inl rfl)
    · exact ZFSet.mem_pair.mpr (Or.inr rfl)
  have hg_cl : ∀ y ∈ B, ⋃₀ y ∈ A := by
    intro y hy
    rcases ZFSet.mem_pair.mp hy with rfl | rfl
    · rw [ZFSet.sUnion_singleton]; exact ZFSet.mem_pair.mpr (Or.inl rfl)
    · rw [ZFSet.sUnion_singleton]; exact ZFSet.mem_pair.mpr (Or.inr rfl)
  have hAB_emb : IsEmbeddable A B :=
    ⟨zlambda A B (fun x ↦ {x}), IsInjective.mk (isFunc_zlambda hf_cl) fun x₁ _ x₂ _ y _ h₁ h₂ ↦
      ZFSet.singleton_inj.mp ((lambda_spec.mp h₁).2.2.symm.trans (lambda_spec.mp h₂).2.2)⟩
  have hBA_emb : IsEmbeddable B A := by
    refine ⟨zlambda B A (fun y ↦ ⋃₀ y), IsInjective.mk (isFunc_zlambda hg_cl)
      fun y₁ hy₁ y₂ hy₂ x _ h₁ h₂ ↦ ?_⟩
    have heq : ⋃₀ y₁ = ⋃₀ y₂ :=
      (lambda_spec.mp h₁).2.2.symm.trans (lambda_spec.mp h₂).2.2
    rcases ZFSet.mem_pair.mp hy₁ with rfl | rfl <;>
      rcases ZFSet.mem_pair.mp hy₂ with rfl | rfl
    · rfl
    · rw [ZFSet.sUnion_singleton, ZFSet.sUnion_singleton] at heq
      exact (hne_01 heq).elim
    · rw [ZFSet.sUnion_singleton, ZFSet.sUnion_singleton] at heq
      exact (hne_01 heq.symm).elim
    · rfl
  exact ⟨A, B, hAB_ne, ⟨∅, ZFSet.mem_pair.mpr (Or.inl rfl)⟩,
    ⟨{∅}, ZFSet.mem_pair.mpr (Or.inl rfl)⟩, hAB_emb, hBA_emb,
    isIso_of_biembedding hAB_emb hBA_emb⟩

end Papers.arxiv_2604_24195

end
