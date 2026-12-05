module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zemer Kosloff, Dalibor Volny, "Strong
   invariance principles in deterministic systems", arXiv:2610.22073v1,
   https://arxiv.org/abs/2610.22073v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_22073.LogScales
public import Papers.arxiv_2610_22073.RademacherConcentration

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi

/-!
# Construction of the Special Function `f`, Independent Approximation `Z_j`, and Claim 2.4

Formalizes Section 2 of `arXiv:2610.22073`:

- `ChandgotiaKosloffSanadhya2026Prop31`: explicit named `Prop` hypothesis for Proposition 3.1 of
  Chandgotia–Kosloff–Sanadhya (`arXiv:2610.17516`), used inductively in Section 2 to construct
  independent Rademacher processes in arbitrary aperiodic probability-preserving systems.
- `KosloffVolnyRademacherFamily`: the sequence `h̄_k : X → ℝ` of measurable Rademacher functions
  whose shifted blocks `{h̄_k ∘ T^[j] : 0 ≤ j ≤ 2 d_k + p_k}` are mutually independent across
  `k` and `j`, together with `exists_rademacherFamily_of_cks2026` (conditional existence in any
  aperiodic system), `bernoulliShift_rademacherFamily`, and
  `bilateralBernoulliShift_rademacherFamily` (unconditional intended-domain witnesses, plus
  `exists_aperiodic_standardBorel_equiv_witness`).
- `fBar`, `blockSum`, `specialTerm`, `specialFunRaw`, `specialFun`, and Proposition 2.1
  (`memLp_specialFun_two`: `f ∈ L²(X, μ)`).
- `indepZ` and Claim 2.4 (`iIndepFun_indepZ`: `(Z_j)_{j=1}^∞` is a sequence of independent
  random variables).

## Main declarations

- `Papers.«arxiv-2610.22073».ChandgotiaKosloffSanadhya2026Prop31`
- `Papers.«arxiv-2610.22073».KosloffVolnyRademacherFamily`
- `Papers.«arxiv-2610.22073».exists_rademacherFamily_of_cks2026`
- `Papers.«arxiv-2610.22073».bernoulliShift_rademacherFamily`
- `Papers.«arxiv-2610.22073».bilateralBernoulliShift_rademacherFamily`
- `Papers.«arxiv-2610.22073».exists_aperiodic_standardBorel_equiv_witness`
- `Papers.«arxiv-2610.22073».specialFunRaw`, `Papers.«arxiv-2610.22073».specialFun`
- `Papers.«arxiv-2610.22073».memLp_specialFun_two`
- `Papers.«arxiv-2610.22073».indepZ`, `Papers.«arxiv-2610.22073».iIndepFun_indepZ`.

## Source correspondence

`Strong_invariance_principle-2.tex` (`arXiv:2610.22073`):
- Section 2 (`\cite{chandgotia2026alpernlemmaindependentpartition}`, lines 190–205):
  `ChandgotiaKosloffSanadhya2026Prop31`, `KosloffVolnyRademacherFamily`,
  `exists_rademacherFamily_of_cks2026`, `specialFun`.
- Section 2 Proposition 2.1 (lines 206–221): `memLp_specialFun_two`.
- Section 2.1 Claim 2.4 (`\label{eq: ...}`, lines 233–248): `indepZ`, `iIndepFun_indepZ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22073

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology

/-! ### 1. Inductive Rademacher Family & Intended-Domain Witnesses -/

section RademacherFamily

/-- **Chandgotia–Kosloff–Sanadhya (2026), Proposition 3.1** (`arXiv:2610.17516`,
`chandgotia2026alpernlemmaindependentpartition`): in any aperiodic probability-preserving
standard Borel system `(X, μ, T)` with bi-measurable `T : X ≃ᵐ X`, given any finite collection
of finite-valued measurable real random variables `(g_i)_{i : ι}` and any horizon `M : ℕ`, there
exists a `{±1}`-valued measurable Rademacher function `h : X → ℝ` whose shifts
`h ∘ T^[0], ..., h ∘ T^[M]` are mutually independent and jointly independent of `(g_i)_{i : ι}`.

Stated as an explicit universe-polymorphic `Prop` hypothesis rather than an axiom because
`arXiv:2610.17516` is a 2026 preprint. -/
@[expose] def ChandgotiaKosloffSanadhya2026Prop31.{u} : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X}, MeasurePreserving T μ μ → IsAperiodic T μ →
    ∀ (M : ℕ) {ι : Type u} [Fintype ι] (g : ι → X → ℝ),
      (∀ i, Measurable (g i) ∧ (Set.range (g i)).Finite) →
      ∃ h : X → ℝ, Measurable h ∧ IsRademacher h μ ∧
        (∀ x, h x = 1 ∨ h x = -1) ∧
        iIndepFun (fun j : Fin (M + 1) ↦ h ∘ (T : X → X)^[j.1]) μ ∧
        IndepFun (fun x (j : Fin (M + 1)) ↦ h ((T : X → X)^[j.1] x))
          (fun x (i : ι) ↦ g i x) μ

/-- Sequence of Rademacher observables `(h̄_k)_{k : ℕ}` in Section 2 of `arXiv:2610.22073`:
each `h̄_k` is measurable and Rademacher, and the shifted family
`{h̄_k ∘ T^[j] : k : ℕ, 0 ≤ j ≤ 2 d_k + p_k}` is jointly independent under `μ`. -/
structure KosloffVolnyRademacherFamily {X : Type*} [MeasurableSpace X]
    (T : X → X) (μ : Measure X) where
  /-- Base Rademacher observable at scale `k`. -/
  hBar : ℕ → X → ℝ
  /-- Measurability of each `h̄_k`. -/
  measurable_hBar : ∀ k, Measurable (hBar k)
  /-- Each `h̄_k` has Rademacher distribution under `μ`. -/
  isRademacher_hBar : ∀ k, IsRademacher (hBar k) μ
  /-- Joint independence of `{h̄_k ∘ T^[j] : k : ℕ, 0 ≤ j ≤ 2 d_k + p_k}`. -/
  iIndepFun_hBar_shift :
    iIndepFun (fun p : (k : ℕ) × Fin (2 * dSeq k + pSeq k + 1) ↦ hBar p.1 ∘ T^[p.2.1]) μ

lemma KosloffVolnyRademacherFamily.measurable_shift {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (fam : KosloffVolnyRademacherFamily T μ)
    (hT : Measurable T) (k j : ℕ) : Measurable (fun x ↦ fam.hBar k (T^[j] x)) :=
  (fam.measurable_hBar k).comp (hT.iterate j)

lemma KosloffVolnyRademacherFamily.isRademacher_shift {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (fam : KosloffVolnyRademacherFamily T μ)
    (hT : MeasurePreserving T μ μ) (k j : ℕ) :
    IsRademacher (fun x ↦ fam.hBar k (T^[j] x)) μ := by
  have hTj : MeasurePreserving (T^[j]) μ μ := hT.iterate j
  refine ⟨(fam.measurable_shift hT.measurable k j).aemeasurable, ?_⟩
  change μ.map (fam.hBar k ∘ T^[j]) = TauCeti.Probability.rademacherMeasure
  rw [← Measure.map_map (fam.measurable_hBar k) hTj.measurable, hTj.map_eq,
    (fam.isRademacher_hBar k).map_eq]

/-- Any finite collection of shifted Rademacher variables `h̄_{k(i)} ∘ T^[t(i)]` indexed injectively
into `{(k, t) : t ≤ 2 d_k + p_k}` is mutually independent. -/
lemma KosloffVolnyRademacherFamily.iIndepFun_of_injOn {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (fam : KosloffVolnyRademacherFamily T μ)
    {ι : Type*} (s : Finset ι) (kOf tOf : ι → ℕ)
    (hbnd : ∀ i ∈ s, tOf i ≤ 2 * dSeq (kOf i) + pSeq (kOf i))
    (hinj : Set.InjOn (fun i ↦ (kOf i, tOf i)) s) :
    iIndepFun (fun i : s ↦ fam.hBar (kOf i.1) ∘ T^[tOf i.1]) μ := by
  let emb : s → (k : ℕ) × Fin (2 * dSeq k + pSeq k + 1) :=
    fun i ↦ ⟨kOf i.1, ⟨tOf i.1, Nat.lt_succ_of_le (hbnd i.1 i.2)⟩⟩
  have hemb : Function.Injective emb := by
    intro i j hij
    have h1 : kOf i.1 = kOf j.1 := congrArg Sigma.fst hij
    have h2 : tOf i.1 = tOf j.1 := by simpa [emb] using congrArg (fun z ↦ z.2.1) hij
    exact Subtype.ext (hinj i.2 j.2 (Prod.ext h1 h2))
  exact fam.iIndepFun_hBar_shift.precomp (g := emb) hemb

private lemma iIndepFun_sumElim_of_indepFun
    {Ω ι₁ ι₂ E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
    {f₁ : ι₁ → Ω → E} {f₂ : ι₂ → Ω → E}
    (hf₁ : iIndepFun f₁ μ) (hf₂ : iIndepFun f₂ μ)
    (h12 : IndepFun (fun ω j ↦ f₂ j ω) (fun ω i ↦ f₁ i ω) μ) :
    iIndepFun (Sum.elim f₁ f₂) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ : Finset ι₁ := S.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
  let S₂ : Finset ι₂ := S.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
  have hS₁ : ∀ i, i ∈ S₁ ↔ Sum.inl i ∈ S := fun _ ↦ Finset.mem_preimage
  have hS₂ : ∀ j, j ∈ S₂ ↔ Sum.inr j ∈ S := fun _ ↦ Finset.mem_preimage
  let A₁ : Set Ω := ⋂ i ∈ S₁, f₁ i ⁻¹' sets (Sum.inl i)
  let A₂ : Set Ω := ⋂ j ∈ S₂, f₂ j ⁻¹' sets (Sum.inr j)
  have hinter_eq : (⋂ x ∈ S, Sum.elim f₁ f₂ x ⁻¹' sets x) = A₁ ∩ A₂ := by
    ext ω
    simp only [mem_iInter, mem_preimage, mem_inter_iff, A₁, A₂]
    constructor
    · intro h
      exact ⟨fun i hi ↦ h (Sum.inl i) ((hS₁ i).mp hi),
        fun j hj ↦ h (Sum.inr j) ((hS₂ j).mp hj)⟩
    · rintro ⟨h₁, h₂⟩ (i | j) hx
      · exact h₁ i ((hS₁ i).mpr hx)
      · exact h₂ j ((hS₂ j).mpr hx)
  have hA₁_eq :
      A₁ = (fun ω i ↦ f₁ i ω) ⁻¹' Set.pi (S₁ : Set ι₁) (fun i ↦ sets (Sum.inl i)) := by
    ext ω
    simp [A₁]
  have hA₂_eq :
      A₂ = (fun ω j ↦ f₂ j ω) ⁻¹' Set.pi (S₂ : Set ι₂) (fun j ↦ sets (Sum.inr j)) := by
    ext ω
    simp [A₂]
  have hm₁ : MeasurableSet (Set.pi (S₁ : Set ι₁) (fun i ↦ sets (Sum.inl i))) :=
    MeasurableSet.pi S₁.countable_toSet fun i hi ↦
      hsets (Sum.inl i) ((hS₁ i).mp hi)
  have hm₂ : MeasurableSet (Set.pi (S₂ : Set ι₂) (fun j ↦ sets (Sum.inr j))) :=
    MeasurableSet.pi S₂.countable_toSet fun j hj ↦
      hsets (Sum.inr j) ((hS₂ j).mp hj)
  have hind_pair : μ (A₁ ∩ A₂) = μ A₁ * μ A₂ := by
    rw [hA₁_eq, hA₂_eq, inter_comm, mul_comm]
    exact h12.measure_inter_preimage_eq_mul _ _ hm₂ hm₁
  have hA₁_prod : μ A₁ = ∏ i ∈ S₁, μ (f₁ i ⁻¹' sets (Sum.inl i)) :=
    hf₁.measure_inter_preimage_eq_mul S₁ fun i hi ↦
      hsets (Sum.inl i) ((hS₁ i).mp hi)
  have hA₂_prod : μ A₂ = ∏ j ∈ S₂, μ (f₂ j ⁻¹' sets (Sum.inr j)) :=
    hf₂.measure_inter_preimage_eq_mul S₂ fun j hj ↦
      hsets (Sum.inr j) ((hS₂ j).mp hj)
  have hdisj : Disjoint (S₁.image Sum.inl) (S₂.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, h⟩
    cases h
  have hS_eq : S = (S₁.image Sum.inl).disjUnion (S₂.image Sum.inr) hdisj := by
    ext (i | j)
    · simp [hS₁]
    · simp [hS₂]
  rw [hinter_eq, hind_pair, hA₁_prod, hA₂_prod]
  conv_rhs =>
    rw [hS_eq, Finset.prod_disjUnion,
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  rfl

/-- Inductive construction of `KosloffVolnyRademacherFamily (T : X → X) μ` in any aperiodic
probability-preserving standard Borel system `(X, μ, T)` assuming
`ChandgotiaKosloffSanadhya2026Prop31`. -/
theorem exists_rademacherFamily_of_cks2026.{u}
    (hCKS : ChandgotiaKosloffSanadhya2026Prop31.{u})
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (hAp : IsAperiodic T μ) :
    Nonempty (KosloffVolnyRademacherFamily (T : X → X) μ) := by
  let PrefixState : ℕ → Type u := fun K ↦
    {h : Fin (K + 1) → X → ℝ //
      (∀ k : Fin (K + 1), Measurable (h k) ∧ IsRademacher (h k) μ ∧
        (∀ x, h k x = 1 ∨ h k x = -1)) ∧
      iIndepFun (fun p : (k : Fin (K + 1)) × Fin (2 * dSeq k.1 + pSeq k.1 + 1) ↦
        h p.1 ∘ (T : X → X)^[p.2.1]) μ}
  have hZero : PrefixState 0 := by
    have hex0 := hCKS (T := T) hT hAp (2 * dSeq 0 + pSeq 0)
      (fun i : ULift.{u} PEmpty ↦ PEmpty.elim i.down) (fun i ↦ PEmpty.elim i.down)
    let h0 := Classical.choose hex0
    obtain ⟨hm0, hrad0, hval0, hind0, -⟩ := Classical.choose_spec hex0
    refine ⟨fun _ ↦ h0, fun _ ↦ ⟨hm0, hrad0, hval0⟩, ?_⟩
    let e : ((k : Fin 1) × Fin (2 * dSeq k.1 + pSeq k.1 + 1)) →
        Fin (2 * dSeq 0 + pSeq 0 + 1) :=
      fun p ↦ ⟨p.2.1, by
        have h0' : p.1.1 = 0 := by simp [Fin.eq_zero p.1]
        convert p.2.2 using 2
        rw [h0']⟩
    have he : Function.Injective e := by
      intro p q hpq
      rcases p with ⟨pk, pt⟩
      rcases q with ⟨qk, qt⟩
      simp only [e, Fin.mk.injEq] at hpq
      have hpk : pk = qk := Fin.ext (by simp [Fin.eq_zero pk, Fin.eq_zero qk])
      subst hpk
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hpq))
    exact hind0.precomp (g := e) he
  let hStep : ∀ K : ℕ, PrefixState K → PrefixState (K + 1) := fun K st ↦ by
    let IdxPrev := ULift.{u} ((k : Fin (K + 1)) × Fin (2 * dSeq k.1 + pSeq k.1 + 1))
    let gPrev : IdxPrev → X → ℝ := fun p ↦ st.1 p.down.1 ∘ (T : X → X)^[p.down.2.1]
    have hgPrev_cond : ∀ p : IdxPrev, Measurable (gPrev p) ∧ (Set.range (gPrev p)).Finite :=
      fun p ↦ ⟨(st.2.1 p.down.1).1.comp (T.measurable.iterate p.down.2.1), by
        refine ((Set.finite_singleton (-1 : ℝ)).insert 1).subset ?_
        rintro _ ⟨x, rfl⟩
        exact (st.2.1 p.down.1).2.2 ((T : X → X)^[p.down.2.1] x)⟩
    have hexNext := hCKS (T := T) hT hAp (2 * dSeq (K + 1) + pSeq (K + 1)) gPrev hgPrev_cond
    let hNext := Classical.choose hexNext
    obtain ⟨hmNext, hradNext, hvalNext, hindNext, hcrossNext⟩ := Classical.choose_spec hexNext
    have hgPrev_indep : iIndepFun gPrev μ := st.2.2.precomp (g := ULift.down) ULift.down_injective
    have hsum_indep :
        iIndepFun (Sum.elim gPrev
          (fun j : Fin (2 * dSeq (K + 1) + pSeq (K + 1) + 1) ↦
            hNext ∘ (T : X → X)^[j.1])) μ :=
      iIndepFun_sumElim_of_indepFun hgPrev_indep hindNext hcrossNext
    let hCur : Fin (K + 2) → X → ℝ := Fin.snoc (α := fun _ ↦ X → ℝ) st.1 hNext
    refine ⟨hCur, ?_, ?_⟩
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · simpa [hCur] using ⟨hmNext, hradNext, hvalNext⟩
      · intro i
        simpa [hCur] using st.2.1 i
    · let e : ((k : Fin (K + 2)) × Fin (2 * dSeq k.1 + pSeq k.1 + 1)) →
          IdxPrev ⊕ Fin (2 * dSeq (K + 1) + pSeq (K + 1) + 1) :=
        fun p ↦ if hk : p.1.1 < K + 1 then
          Sum.inl (ULift.up ⟨⟨p.1.1, hk⟩, p.2⟩)
        else
          Sum.inr ⟨p.2.1, by
            have hEq : p.1.1 = K + 1 := by omega
            convert p.2.2 using 2
            rw [hEq]⟩
      have he : Function.Injective e := by
        intro p q hpq
        rcases p with ⟨pk, pt⟩
        rcases q with ⟨qk, qt⟩
        dsimp [e] at hpq
        split_ifs at hpq with h1 h2 h2
        · simp only [Sum.inl.injEq] at hpq
          have h_inner := congrArg ULift.down hpq
          have hfst : pk.1 = qk.1 := by simpa using congrArg Sigma.fst h_inner
          have hsnd : pt.1 = qt.1 := by simpa using congrArg (fun z ↦ z.2.1) h_inner
          have hpk : pk = qk := Fin.ext hfst
          subst hpk
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hsnd))
        · simp only [Sum.inr.injEq, Fin.mk.injEq] at hpq
          have hpk : pk = qk := Fin.ext (by omega)
          subst hpk
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hpq))
      have hcomp : (Sum.elim gPrev (fun j : Fin (2 * dSeq (K + 1) + pSeq (K + 1) + 1) ↦
          hNext ∘ (T : X → X)^[j.1])) ∘ e =
          fun p : (k : Fin (K + 2)) × Fin (2 * dSeq k.1 + pSeq k.1 + 1) ↦
            hCur p.1 ∘ (T : X → X)^[p.2.1] := by
        ext p x
        dsimp [e, gPrev, hCur]
        split_ifs with hk
        · have hp_eq : p.1 = Fin.castSucc ⟨p.1.1, hk⟩ := by ext; rfl
          have hsnoc : Fin.snoc (α := fun _ ↦ X → ℝ) st.1 hNext p.1 = st.1 ⟨p.1.1, hk⟩ := by
            calc Fin.snoc (α := fun _ ↦ X → ℝ) st.1 hNext p.1
                = Fin.snoc (α := fun _ ↦ X → ℝ) st.1 hNext (Fin.castSucc ⟨p.1.1, hk⟩) := by
                    rw [← hp_eq]
              _ = st.1 ⟨p.1.1, hk⟩ := Fin.snoc_castSucc _ _ _
          simp only [Sum.elim_inl, Function.comp_apply, hsnoc]
        · have hlast : p.1 = Fin.last (K + 1) := by ext; simp; omega
          simp only [Sum.elim_inr, Function.comp_apply, hlast, Fin.snoc_last]
      rw [← hcomp]
      exact hsum_indep.precomp (g := e) he
  have hStep_fst : ∀ (K : ℕ) (st : PrefixState K),
      (hStep K st).1 =
        Fin.snoc (α := fun _ ↦ X → ℝ) st.1
          (Classical.choose (hCKS (T := T) hT hAp (2 * dSeq (K + 1) + pSeq (K + 1))
            (fun p : ULift.{u} ((k : Fin (K + 1)) × Fin (2 * dSeq k.1 + pSeq k.1 + 1)) ↦
              st.1 p.down.1 ∘ (T : X → X)^[p.down.2.1])
            (fun p ↦ ⟨(st.2.1 p.down.1).1.comp (T.measurable.iterate p.down.2.1),
              ((Set.finite_singleton (-1 : ℝ)).insert 1).subset fun _ ⟨x, hx⟩ ↦
                hx ▸ (st.2.1 p.down.1).2.2 ((T : X → X)^[p.down.2.1] x)⟩))) :=
    fun _ _ ↦ rfl
  let seq : ∀ K : ℕ, PrefixState K := Nat.rec hZero hStep
  have hCompat : ∀ (K k : ℕ) (hk : k ≤ K),
      (seq K).1 ⟨k, Nat.lt_succ_of_le hk⟩ = (seq k).1 (Fin.last k) := by
    intro K
    induction K with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
    | succ K ih =>
      intro k hk
      rcases Nat.of_le_succ hk with hkK | rfl
      · have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hkK)⟩ : Fin (K + 2)) =
            Fin.castSucc ⟨k, Nat.lt_succ_of_le hkK⟩ := by ext; rfl
        have hsnoc : (seq (K + 1)).1 ⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hkK)⟩ =
            (seq K).1 ⟨k, Nat.lt_succ_of_le hkK⟩ := by
          change (hStep K (seq K)).1 ⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hkK)⟩ = _
          rw [hStep_fst, hcast, Fin.snoc_castSucc]
        rw [hsnoc, ih k hkK]
      · rfl
  refine ⟨⟨fun k ↦ (seq k).1 (Fin.last k),
    fun k ↦ ((seq k).2.1 (Fin.last k)).1,
    fun k ↦ ((seq k).2.1 (Fin.last k)).2.1, ?_⟩⟩
  rw [iIndepFun_iff_finset]
  intro s
  let K : ℕ := s.sup Sigma.fst
  let emb : s → (k : Fin (K + 1)) × Fin (2 * dSeq k.1 + pSeq k.1 + 1) :=
    fun p ↦ ⟨⟨p.1.1, Nat.lt_succ_of_le (Finset.le_sup p.2)⟩, p.1.2⟩
  have hemb : Function.Injective emb := by
    intro p q hpq
    rcases p with ⟨⟨pk, pt⟩, hp⟩
    rcases q with ⟨⟨qk, qt⟩, hq⟩
    have hfst : pk = qk := by simpa [emb] using congrArg (fun z ↦ z.1.1) hpq
    have hsnd : pt.1 = qt.1 := by simpa [emb] using congrArg (fun z ↦ z.2.1) hpq
    subst hfst
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hsnd)))
  have hcomp : (fun p : (k : Fin (K + 1)) × Fin (2 * dSeq k.1 + pSeq k.1 + 1) ↦
      (seq K).1 p.1 ∘ (T : X → X)^[p.2.1]) ∘ emb =
      fun p : s ↦ (seq p.1.1).1 (Fin.last p.1.1) ∘ (T : X → X)^[p.1.2.1] := by
    ext p x
    dsimp [emb]
    rw [hCompat K p.1.1 (Finset.le_sup p.2)]
  change iIndepFun (fun p : s ↦ (seq p.1.1).1 (Fin.last p.1.1) ∘ (T : X → X)^[p.1.2.1]) μ
  rw [← hcomp]
  exact (seq K).2.2.precomp (g := emb) hemb

/-- Canonical infinite Rademacher product space `(ℕ × ℕ) → ℝ` providing an unconditional,
zero-axiom intended-domain witness for `KosloffVolnyRademacherFamily`. -/
abbrev BernoulliShiftSpace : Type := (ℕ × ℕ) → ℝ

/-- Infinite product of Rademacher measures on `(ℕ × ℕ) → ℝ`. -/
@[expose] def bernoulliShiftMeasure : Measure BernoulliShiftSpace :=
  Measure.infinitePi (fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure)

scoped instance instIsProbabilityMeasureBernoulliShift :
    IsProbabilityMeasure bernoulliShiftMeasure := by
  dsimp [bernoulliShiftMeasure]
  infer_instance

/-- Left shift along the time coordinate `(k, j) ↦ (k, j + 1)` on `(ℕ × ℕ) → ℝ`. -/
@[expose] def bernoulliShiftMap (ω : BernoulliShiftSpace) : BernoulliShiftSpace :=
  fun p ↦ ω (p.1, p.2 + 1)

lemma bernoulliShiftMap_iterate (m : ℕ) (ω : BernoulliShiftSpace) (p : ℕ × ℕ) :
    (bernoulliShiftMap^[m] ω) p = ω (p.1, p.2 + m) := by
  induction m generalizing ω with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, bernoulliShiftMap]
    congr 1

lemma measurePreserving_bernoulliShiftMap :
    MeasurePreserving bernoulliShiftMap bernoulliShiftMeasure bernoulliShiftMeasure := by
  have hm : Measurable bernoulliShiftMap :=
    Measurable.of_eval fun p : ℕ × ℕ ↦ measurable_pi_apply (p.1, p.2 + 1)
  refine ⟨hm, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hm (.pi s.countable_toSet (fun i _ ↦ ht i))]
  let f : (ℕ × ℕ) → (ℕ × ℕ) := fun p ↦ (p.1, p.2 + 1)
  have hf_inj : Function.Injective f := by
    intro p q h
    simp only [f, Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  classical
  let t' : (ℕ × ℕ) → Set ℝ := fun q ↦
    if h : ∃ p ∈ s, f p = q then t h.choose else Set.univ
  have ht'_meas : ∀ q ∈ s.image f, MeasurableSet (t' q) := by
    intro q _
    dsimp [t']
    split_ifs with h
    · exact ht h.choose
    · exact MeasurableSet.univ
  have hpre : bernoulliShiftMap ⁻¹' (Set.pi s t) = Set.pi (s.image f) t' := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, forall_exists_index,
      and_imp]
    constructor
    · intro h q p hp hpq
      have hex : ∃ p' ∈ s, f p' = q := ⟨p, hp, hpq⟩
      dsimp [t']
      simp only [hex, ↓reduceDIte]
      have heq : hex.choose = p := hf_inj (hex.choose_spec.2.trans hpq.symm)
      rw [heq, ← hpq]
      exact h p hp
    · intro h p hp
      have hq := h (f p) p hp rfl
      have hex : ∃ p' ∈ s, f p' = f p := ⟨p, hp, rfl⟩
      dsimp [t'] at hq
      simp only [hex, ↓reduceDIte] at hq
      have heq : hex.choose = p := hf_inj hex.choose_spec.2
      rw [heq] at hq
      exact hq
  rw [hpre]
  change Measure.infinitePi (fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure)
    (Set.pi (s.image f) t') = _
  rw [Measure.infinitePi_pi _ ht'_meas, Finset.prod_image hf_inj.injOn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  dsimp [t']
  have hex : ∃ p' ∈ s, f p' = f p := ⟨p, hp, rfl⟩
  simp only [hex, ↓reduceDIte]
  rw [hf_inj hex.choose_spec.2]

lemma isAperiodic_bernoulliShiftMap :
    IsAperiodic bernoulliShiftMap bernoulliShiftMeasure := by
  rw [isAperiodic_iff_measure_periodicPts_eq_zero]
  have hcov : Function.periodicPts bernoulliShiftMap ⊆
      ⋃ (m : ℕ) (_ : 1 ≤ m), {ω : BernoulliShiftSpace | bernoulliShiftMap^[m] ω = ω} := by
    intro ω hω
    rw [Function.mem_periodicPts] at hω
    rcases hω with ⟨m, hm0, hm⟩
    exact mem_iUnion₂.mpr ⟨m, Nat.one_le_iff_ne_zero.mpr hm0.ne', hm⟩
  refine measure_mono_null hcov
    ((measure_biUnion_null_iff (Set.to_countable {m : ℕ | 1 ≤ m})).mpr ?_)
  intro m hm
  have hpos_m : 1 ≤ m := hm
  have hae0 : ∀ᵐ ω ∂bernoulliShiftMeasure, ω (0, 0) = 1 ∨ ω (0, 0) = -1 := by
    apply TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure) (0, 0)).map_eq
  have hnull_compl : bernoulliShiftMeasure {ω : BernoulliShiftSpace |
      ¬(ω (0, 0) = 1 ∨ ω (0, 0) = -1)} = 0 :=
    ae_iff.mp hae0
  have hbound : ∀ N : ℕ,
      bernoulliShiftMeasure {ω : BernoulliShiftSpace | bernoulliShiftMap^[m] ω = ω} ≤
        ((1 / 2 : ℝ≥0∞) ^ (N + 1)) + ((1 / 2 : ℝ≥0∞) ^ (N + 1)) := by
    intro N
    let idx : Finset (ℕ × ℕ) := (Finset.range (N + 1)).image (fun r ↦ (0, r * m))
    have hinj : Set.InjOn (fun r ↦ ((0, r * m) : ℕ × ℕ)) (Finset.range (N + 1)) := by
      intro r₁ _ r₂ _ h
      simp only [Prod.mk.injEq, true_and] at h
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) h
    have hcard : idx.card = N + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    let C1 : Set BernoulliShiftSpace := Set.pi idx (fun _ ↦ {1})
    let C2 : Set BernoulliShiftSpace := Set.pi idx (fun _ ↦ {-1})
    let C3 : Set BernoulliShiftSpace := {ω | ¬(ω (0, 0) = 1 ∨ ω (0, 0) = -1)}
    have hsub : {ω : BernoulliShiftSpace | bernoulliShiftMap^[m] ω = ω} ⊆ C1 ∪ C2 ∪ C3 := by
      intro ω hω
      by_cases h0 : ω (0, 0) = 1 ∨ ω (0, 0) = -1
      · have hiter : ∀ r : ℕ, ω (0, r * m) = ω (0, 0) := by
          intro r
          have hfix : bernoulliShiftMap^[r * m] ω = ω := by
            rw [mul_comm, Function.iterate_mul]
            exact Function.IsFixedPt.iterate hω r
          have := congrFun hfix (0, 0)
          rwa [bernoulliShiftMap_iterate, zero_add] at this
        rcases h0 with h1 | hm1
        · left; left
          simp only [C1, Set.mem_pi, Finset.mem_coe, Finset.mem_image, idx, forall_exists_index,
            and_imp, mem_singleton_iff]
          intro q r _ hq; rw [← hq, hiter r, h1]
        · left; right
          simp only [C2, Set.mem_pi, Finset.mem_coe, Finset.mem_image, idx, forall_exists_index,
            and_imp, mem_singleton_iff]
          intro q r _ hq; rw [← hq, hiter r, hm1]
      · right; exact h0
    have hC1 : bernoulliShiftMeasure C1 = (1 / 2 : ℝ≥0∞) ^ (N + 1) := by
      change Measure.infinitePi (fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure)
        (Set.pi idx (fun _ ↦ {1})) = _
      rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _), Finset.prod_const, hcard]
      simp
    have hC2 : bernoulliShiftMeasure C2 = (1 / 2 : ℝ≥0∞) ^ (N + 1) := by
      change Measure.infinitePi (fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure)
        (Set.pi idx (fun _ ↦ {-1})) = _
      rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _), Finset.prod_const, hcard]
      simp
    calc bernoulliShiftMeasure {ω | bernoulliShiftMap^[m] ω = ω}
        ≤ bernoulliShiftMeasure (C1 ∪ C2 ∪ C3) := measure_mono hsub
      _ ≤ bernoulliShiftMeasure (C1 ∪ C2) + bernoulliShiftMeasure C3 := measure_union_le _ _
      _ ≤ bernoulliShiftMeasure C1 + bernoulliShiftMeasure C2 + bernoulliShiftMeasure C3 :=
          add_le_add_left (measure_union_le C1 C2) _
      _ = (1 / 2 : ℝ≥0∞) ^ (N + 1) + (1 / 2 : ℝ≥0∞) ^ (N + 1) := by
          rw [hC1, hC2, hnull_compl, add_zero]
  have htend : Tendsto (fun N : ℕ ↦
      ((1 / 2 : ℝ≥0∞) ^ (N + 1)) + ((1 / 2 : ℝ≥0∞) ^ (N + 1))) atTop (nhds 0) := by
    have h1 :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1)).comp
        (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply, zero_add] using h1.add h1
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hbound)

/-- Unconditional intended-domain witness of `KosloffVolnyRademacherFamily` on the infinite
Rademacher Bernoulli shift `(ℕ × ℕ) → ℝ`. -/
@[expose] def bernoulliShift_rademacherFamily :
    KosloffVolnyRademacherFamily bernoulliShiftMap bernoulliShiftMeasure where
  hBar k ω := ω (k, 0)
  measurable_hBar k := measurable_pi_apply (k, 0)
  isRademacher_hBar k :=
    ⟨(measurable_pi_apply (k, 0)).aemeasurable,
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure) (k, 0)).map_eq⟩
  iIndepFun_hBar_shift := by
    let e : ((k : ℕ) × Fin (2 * dSeq k + pSeq k + 1)) → ℕ × ℕ := fun p ↦ (p.1, p.2.1)
    have he : Function.Injective e := by
      intro p q hpq
      rcases p with ⟨pk, pt⟩
      rcases q with ⟨qk, qt⟩
      simp only [e, Prod.mk.injEq] at hpq
      rcases hpq with ⟨rfl, ht⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext ht))
    have hcomp : (fun q : ℕ × ℕ ↦ fun ω : BernoulliShiftSpace ↦ ω q) ∘ e =
        fun p : (k : ℕ) × Fin (2 * dSeq k + pSeq k + 1) ↦
          (fun ω : BernoulliShiftSpace ↦ ω (p.1, 0)) ∘ bernoulliShiftMap^[p.2.1] := by
      ext p ω
      dsimp [e]
      rw [bernoulliShiftMap_iterate, zero_add]
    change iIndepFun (fun p : (k : ℕ) × Fin (2 * dSeq k + pSeq k + 1) ↦
      (fun ω : BernoulliShiftSpace ↦ ω (p.1, 0)) ∘ bernoulliShiftMap^[p.2.1])
      bernoulliShiftMeasure
    rw [← hcomp]
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure)).precomp (g := e) he

/-- Bilateral infinite Rademacher product space `(ℕ × ℤ) → ℝ` providing an unconditional,
zero-axiom intended-domain witness of a bi-measurable aperiodic standard Borel system. -/
abbrev BilateralBernoulliShiftSpace : Type := (ℕ × ℤ) → ℝ

/-- Infinite product of Rademacher measures on `(ℕ × ℤ) → ℝ`. -/
@[expose] def bilateralBernoulliShiftMeasure : Measure BilateralBernoulliShiftSpace :=
  Measure.infinitePi (fun _ : ℕ × ℤ ↦ TauCeti.Probability.rademacherMeasure)

scoped instance instIsProbabilityMeasureBilateralBernoulliShift :
    IsProbabilityMeasure bilateralBernoulliShiftMeasure := by
  dsimp [bilateralBernoulliShiftMeasure]
  infer_instance

/-- Bilateral left shift `(k, j) ↦ (k, j + 1)` as a measurable equivalence of `(ℕ × ℤ) → ℝ`. -/
@[expose] def bilateralBernoulliShiftEquiv :
    BilateralBernoulliShiftSpace ≃ᵐ BilateralBernoulliShiftSpace where
  toFun ω p := ω (p.1, p.2 + 1)
  invFun ω p := ω (p.1, p.2 - 1)
  left_inv ω := funext fun p ↦ by simp
  right_inv ω := funext fun p ↦ by simp
  measurable_toFun := Measurable.of_eval fun p : ℕ × ℤ ↦ measurable_pi_apply (p.1, p.2 + 1)
  measurable_invFun := Measurable.of_eval fun p : ℕ × ℤ ↦ measurable_pi_apply (p.1, p.2 - 1)

private lemma bilateralBernoulliShiftEquiv_iterate (m : ℕ) (ω : BilateralBernoulliShiftSpace)
    (p : ℕ × ℤ) :
    ((bilateralBernoulliShiftEquiv :
      BilateralBernoulliShiftSpace → BilateralBernoulliShiftSpace)^[m] ω) p =
      ω (p.1, p.2 + (m : ℤ)) := by
  induction m generalizing ω with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    change ω (p.1, p.2 + (m : ℤ) + 1) = ω (p.1, p.2 + ((m + 1 : ℕ) : ℤ))
    congr 2
    push_cast
    ring

lemma measurePreserving_bilateralBernoulliShiftEquiv :
    MeasurePreserving bilateralBernoulliShiftEquiv bilateralBernoulliShiftMeasure
      bilateralBernoulliShiftMeasure := by
  have hm : Measurable (bilateralBernoulliShiftEquiv :
      BilateralBernoulliShiftSpace → BilateralBernoulliShiftSpace) :=
    bilateralBernoulliShiftEquiv.measurable
  refine ⟨hm, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hm (.pi s.countable_toSet (fun i _ ↦ ht i))]
  let f : (ℕ × ℤ) → (ℕ × ℤ) := fun p ↦ (p.1, p.2 + 1)
  have hf_inj : Function.Injective f := by
    intro p q h
    simp only [f, Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  classical
  let t' : (ℕ × ℤ) → Set ℝ := fun q ↦
    if h : ∃ p ∈ s, f p = q then t h.choose else Set.univ
  have ht'_meas : ∀ q ∈ s.image f, MeasurableSet (t' q) := by
    intro q _
    dsimp [t']
    split_ifs with h
    · exact ht h.choose
    · exact MeasurableSet.univ
  have hpre :
      (bilateralBernoulliShiftEquiv :
        BilateralBernoulliShiftSpace → BilateralBernoulliShiftSpace) ⁻¹' (Set.pi s t) =
        Set.pi (s.image f) t' := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, forall_exists_index,
      and_imp]
    constructor
    · intro h q p hp hpq
      have hex : ∃ p' ∈ s, f p' = q := ⟨p, hp, hpq⟩
      dsimp [t']
      simp only [hex, ↓reduceDIte]
      have heq : hex.choose = p := hf_inj (hex.choose_spec.2.trans hpq.symm)
      rw [heq, ← hpq]
      exact h p hp
    · intro h p hp
      have hq := h (f p) p hp rfl
      have hex : ∃ p' ∈ s, f p' = f p := ⟨p, hp, rfl⟩
      dsimp [t'] at hq
      simp only [hex, ↓reduceDIte] at hq
      have heq : hex.choose = p := hf_inj hex.choose_spec.2
      rw [heq] at hq
      exact hq
  rw [hpre]
  change Measure.infinitePi (fun _ : ℕ × ℤ ↦ TauCeti.Probability.rademacherMeasure)
    (Set.pi (s.image f) t') = _
  rw [Measure.infinitePi_pi _ ht'_meas, Finset.prod_image hf_inj.injOn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  dsimp [t']
  have hex : ∃ p' ∈ s, f p' = f p := ⟨p, hp, rfl⟩
  simp only [hex, ↓reduceDIte]
  rw [hf_inj hex.choose_spec.2]

lemma isAperiodic_bilateralBernoulliShiftEquiv :
    IsAperiodic bilateralBernoulliShiftEquiv bilateralBernoulliShiftMeasure := by
  let T : BilateralBernoulliShiftSpace → BilateralBernoulliShiftSpace :=
    bilateralBernoulliShiftEquiv
  change IsAperiodic T bilateralBernoulliShiftMeasure
  rw [isAperiodic_iff_measure_periodicPts_eq_zero]
  have hcov : Function.periodicPts T ⊆
      ⋃ (m : ℕ) (_ : 1 ≤ m), {ω : BilateralBernoulliShiftSpace | T^[m] ω = ω} := by
    intro ω hω
    rw [Function.mem_periodicPts] at hω
    rcases hω with ⟨m, hm0, hm⟩
    exact mem_iUnion₂.mpr ⟨m, Nat.one_le_iff_ne_zero.mpr hm0.ne', hm⟩
  refine measure_mono_null hcov
    ((measure_biUnion_null_iff (Set.to_countable {m : ℕ | 1 ≤ m})).mpr ?_)
  intro m hm
  have hpos_m : 1 ≤ m := hm
  have hae0 : ∀ᵐ ω ∂bilateralBernoulliShiftMeasure, ω (0, (0 : ℤ)) = 1 ∨ ω (0, (0 : ℤ)) = -1 := by
    apply TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ × ℤ ↦ TauCeti.Probability.rademacherMeasure) (0, (0 : ℤ))).map_eq
  have hnull_compl : bilateralBernoulliShiftMeasure {ω : BilateralBernoulliShiftSpace |
      ¬(ω (0, (0 : ℤ)) = 1 ∨ ω (0, (0 : ℤ)) = -1)} = 0 :=
    ae_iff.mp hae0
  have hbound : ∀ N : ℕ,
      bilateralBernoulliShiftMeasure {ω : BilateralBernoulliShiftSpace | T^[m] ω = ω} ≤
        ((1 / 2 : ℝ≥0∞) ^ (N + 1)) + ((1 / 2 : ℝ≥0∞) ^ (N + 1)) := by
    intro N
    let idx : Finset (ℕ × ℤ) := (Finset.range (N + 1)).image (fun r ↦ (0, ((r * m : ℕ) : ℤ)))
    have hinj :
        Set.InjOn (fun r ↦ ((0, ((r * m : ℕ) : ℤ)) : ℕ × ℤ)) (Finset.range (N + 1)) := by
      intro r₁ _ r₂ _ h
      simp only [Prod.mk.injEq, true_and, Nat.cast_inj] at h
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) h
    have hcard : idx.card = N + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    let C1 : Set BilateralBernoulliShiftSpace := Set.pi idx (fun _ ↦ {1})
    let C2 : Set BilateralBernoulliShiftSpace := Set.pi idx (fun _ ↦ {-1})
    let C3 : Set BilateralBernoulliShiftSpace :=
      {ω | ¬(ω (0, (0 : ℤ)) = 1 ∨ ω (0, (0 : ℤ)) = -1)}
    have hsub : {ω : BilateralBernoulliShiftSpace | T^[m] ω = ω} ⊆ C1 ∪ C2 ∪ C3 := by
      intro ω hω
      by_cases h0 : ω (0, (0 : ℤ)) = 1 ∨ ω (0, (0 : ℤ)) = -1
      · have hiter : ∀ r : ℕ, ω (0, ((r * m : ℕ) : ℤ)) = ω (0, (0 : ℤ)) := by
          intro r
          have hfix : T^[r * m] ω = ω := by
            rw [mul_comm, Function.iterate_mul]
            exact Function.IsFixedPt.iterate hω r
          have := congrFun hfix (0, (0 : ℤ))
          rwa [bilateralBernoulliShiftEquiv_iterate, zero_add] at this
        rcases h0 with h1 | hm1
        · left; left
          simp only [C1, Set.mem_pi, Finset.mem_coe, Finset.mem_image, idx, forall_exists_index,
            and_imp, mem_singleton_iff]
          intro q r _ hq; rw [← hq, hiter r, h1]
        · left; right
          simp only [C2, Set.mem_pi, Finset.mem_coe, Finset.mem_image, idx, forall_exists_index,
            and_imp, mem_singleton_iff]
          intro q r _ hq; rw [← hq, hiter r, hm1]
      · right; exact h0
    have hC1 : bilateralBernoulliShiftMeasure C1 = (1 / 2 : ℝ≥0∞) ^ (N + 1) := by
      change Measure.infinitePi (fun _ : ℕ × ℤ ↦ TauCeti.Probability.rademacherMeasure)
        (Set.pi idx (fun _ ↦ {1})) = _
      rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _), Finset.prod_const, hcard]
      simp
    have hC2 : bilateralBernoulliShiftMeasure C2 = (1 / 2 : ℝ≥0∞) ^ (N + 1) := by
      change Measure.infinitePi (fun _ : ℕ × ℤ ↦ TauCeti.Probability.rademacherMeasure)
        (Set.pi idx (fun _ ↦ {-1})) = _
      rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _), Finset.prod_const, hcard]
      simp
    calc bilateralBernoulliShiftMeasure {ω | T^[m] ω = ω}
        ≤ bilateralBernoulliShiftMeasure (C1 ∪ C2 ∪ C3) := measure_mono hsub
      _ ≤ bilateralBernoulliShiftMeasure (C1 ∪ C2) + bilateralBernoulliShiftMeasure C3 :=
          measure_union_le _ _
      _ ≤ bilateralBernoulliShiftMeasure C1 + bilateralBernoulliShiftMeasure C2 +
            bilateralBernoulliShiftMeasure C3 :=
          add_le_add_left (measure_union_le C1 C2) _
      _ = (1 / 2 : ℝ≥0∞) ^ (N + 1) + (1 / 2 : ℝ≥0∞) ^ (N + 1) := by
          rw [hC1, hC2, hnull_compl, add_zero]
  have htend : Tendsto (fun N : ℕ ↦
      ((1 / 2 : ℝ≥0∞) ^ (N + 1)) + ((1 / 2 : ℝ≥0∞) ^ (N + 1))) atTop (nhds 0) := by
    have h1 :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1)).comp
        (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply, zero_add] using h1.add h1
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hbound)

/-- Unconditional intended-domain witness of `KosloffVolnyRademacherFamily` on the bilateral
Rademacher Bernoulli shift `(ℕ × ℤ) → ℝ`. -/
@[expose] def bilateralBernoulliShift_rademacherFamily :
    KosloffVolnyRademacherFamily
      (bilateralBernoulliShiftEquiv : BilateralBernoulliShiftSpace → BilateralBernoulliShiftSpace)
      bilateralBernoulliShiftMeasure where
  hBar k ω := ω (k, (0 : ℤ))
  measurable_hBar k := measurable_pi_apply (k, (0 : ℤ))
  isRademacher_hBar k :=
    ⟨(measurable_pi_apply (k, (0 : ℤ))).aemeasurable,
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ × ℤ ↦ TauCeti.Probability.rademacherMeasure) (k, (0 : ℤ))).map_eq⟩
  iIndepFun_hBar_shift := by
    let e : ((k : ℕ) × Fin (2 * dSeq k + pSeq k + 1)) → ℕ × ℤ := fun p ↦ (p.1, (p.2.1 : ℤ))
    have he : Function.Injective e := by
      intro p q hpq
      rcases p with ⟨pk, pt⟩
      rcases q with ⟨qk, qt⟩
      simp only [e, Prod.mk.injEq, Nat.cast_inj] at hpq
      rcases hpq with ⟨rfl, ht⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext ht))
    have hcomp : (fun q : ℕ × ℤ ↦ fun ω : BilateralBernoulliShiftSpace ↦ ω q) ∘ e =
        fun p : (k : ℕ) × Fin (2 * dSeq k + pSeq k + 1) ↦
          (fun ω : BilateralBernoulliShiftSpace ↦ ω (p.1, (0 : ℤ))) ∘
            (bilateralBernoulliShiftEquiv :
              BilateralBernoulliShiftSpace → BilateralBernoulliShiftSpace)^[p.2.1] := by
      ext p ω
      dsimp [e]
      rw [bilateralBernoulliShiftEquiv_iterate, zero_add]
    change iIndepFun (fun p : (k : ℕ) × Fin (2 * dSeq k + pSeq k + 1) ↦
      (fun ω : BilateralBernoulliShiftSpace ↦ ω (p.1, (0 : ℤ))) ∘
        (bilateralBernoulliShiftEquiv :
          BilateralBernoulliShiftSpace → BilateralBernoulliShiftSpace)^[p.2.1])
      bilateralBernoulliShiftMeasure
    rw [← hcomp]
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ × ℤ ↦ TauCeti.Probability.rademacherMeasure)).precomp (g := e) he

/-- Unconditional non-vacuity witness for the standing hypotheses of `arXiv:2610.22073`:
there exists a standard Borel probability-preserving invertible system `(X, μ, T)` that is
aperiodic and carries a `KosloffVolnyRademacherFamily (T : X → X) μ`. -/
theorem exists_aperiodic_standardBorel_equiv_witness :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ) (T : X ≃ᵐ X),
      MeasurePreserving T μ μ ∧ IsAperiodic T μ ∧
        Nonempty (KosloffVolnyRademacherFamily (T : X → X) μ) :=
  ⟨BilateralBernoulliShiftSpace, inferInstance, inferInstance,
    bilateralBernoulliShiftMeasure, inferInstance, bilateralBernoulliShiftEquiv,
    measurePreserving_bilateralBernoulliShiftEquiv,
    isAperiodic_bilateralBernoulliShiftEquiv,
    ⟨bilateralBernoulliShift_rademacherFamily⟩⟩

end RademacherFamily

/-! ### 2. Special Function `f` and Proposition 2.1 (`f ∈ L²`) -/

section SpecialFunction

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- Scaled Rademacher observable `f̄_k = α_k h̄_k` (`\bar{f}_k` in Section 2). -/
@[expose] def fBar (fam : KosloffVolnyRademacherFamily T μ) (k : ℕ) (x : X) : ℝ :=
  alphaSeq k * fam.hBar k x

/-- Positive block sum `∑_{i=1}^{p_k} U^i f̄_k`. -/
@[expose] def blockSum (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (k : ℕ) (x : X) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (pSeq k), fBar fam k (T^[i] x)

/-- Scale-`k` coboundary building block
`f_k = ∑_{i=1}^{p_k} U^i f̄_k - U^{d_k}(∑_{i=1}^{p_k} U^i f̄_k)` (Section 2, line 203). -/
@[expose] def specialTerm (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (k : ℕ) (x : X) :
    ℝ :=
  blockSum fam T k x - blockSum fam T k (T^[dSeq k] x)

/-- Unnormalized series `F_raw = ∑_{k=2}^∞ f_k = σ f` (Section 2, line 201). -/
@[expose] def specialFunRaw (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (x : X) : ℝ :=
  ∑' k : ℕ, if 2 ≤ k then specialTerm fam T k x else 0

/-- The special function `f = (1/σ) ∑_{k=2}^∞ f_k` (Section 2, line 201). -/
@[expose] def specialFun (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (x : X) : ℝ :=
  (1 / sigma) * specialFunRaw fam T x

lemma fBar_def (fam : KosloffVolnyRademacherFamily T μ) (k : ℕ) (x : X) :
    fBar fam k x = alphaSeq k * fam.hBar k x := rfl

lemma blockSum_def (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (k : ℕ) (x : X) :
    blockSum fam T k x = ∑ i ∈ Finset.Icc 1 (pSeq k), fBar fam k (T^[i] x) := rfl

lemma specialTerm_def (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (k : ℕ) (x : X) :
    specialTerm fam T k x = blockSum fam T k x - blockSum fam T k (T^[dSeq k] x) := rfl

lemma specialFunRaw_def (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (x : X) :
    specialFunRaw fam T x = ∑' k : ℕ, if 2 ≤ k then specialTerm fam T k x else 0 := rfl

lemma specialFun_def (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (x : X) :
    specialFun fam T x = (1 / sigma) * specialFunRaw fam T x := rfl

lemma measurable_specialTerm (fam : KosloffVolnyRademacherFamily T μ) (hT : Measurable T) (k : ℕ) :
    Measurable (specialTerm fam T k) := by
  unfold specialTerm blockSum fBar
  refine (Finset.measurable_sum _ fun i _ ↦ ?_).sub (Finset.measurable_sum _ fun i _ ↦ ?_)
  · exact measurable_const.mul ((fam.measurable_hBar k).comp (hT.iterate i))
  · exact measurable_const.mul ((fam.measurable_hBar k).comp ((hT.iterate i).comp (hT.iterate _)))

lemma eLpNorm_two_le_of_integral_sq_le {g : X → ℝ} (hm : AEStronglyMeasurable g μ)
    (hint : Integrable (fun x ↦ g x ^ 2) μ) {c : ℝ} (hc : 0 ≤ c)
    (hsq : ∫ x, g x ^ 2 ∂μ ≤ c ^ 2) :
    eLpNorm g 2 μ ≤ ENNReal.ofReal c := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
  simp only [ENNReal.toReal_ofNat]
  have hlint : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg (g x)) 2,
      sq_abs]
  rw [hlint]
  calc (ENNReal.ofReal (∫ x, g x ^ 2 ∂μ)) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal (c ^ 2)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hsq) (by norm_num)
    _ = ENNReal.ofReal ((c ^ 2) ^ (1 / (2 : ℝ))) :=
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg c) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    _ = ENNReal.ofReal c := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hc]

lemma memLp_two_specialTerm [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) (k : ℕ) :
    MemLp (specialTerm fam T k) 2 μ := by
  have h1 : MemLp (fun x ↦ ∑ i ∈ Finset.Icc 1 (pSeq k),
      alphaSeq k * fam.hBar k (T^[i] x)) 2 μ := by
    induction Finset.Icc 1 (pSeq k) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((fam.isRademacher_shift hT k i).memLp.const_mul (alphaSeq k)).add ih
  have h2 : MemLp (fun x ↦ ∑ i ∈ Finset.Icc 1 (pSeq k),
      alphaSeq k * fam.hBar k (T^[i + dSeq k] x)) 2 μ := by
    induction Finset.Icc 1 (pSeq k) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((fam.isRademacher_shift hT k (i + dSeq k)).memLp.const_mul (alphaSeq k)).add ih
  have heq : specialTerm fam T k =
      (fun x ↦ ∑ i ∈ Finset.Icc 1 (pSeq k), alphaSeq k * fam.hBar k (T^[i] x)) -
      (fun x ↦ ∑ i ∈ Finset.Icc 1 (pSeq k), alphaSeq k * fam.hBar k (T^[i + dSeq k] x)) := by
    ext x
    simp [specialTerm, blockSum, fBar, Function.iterate_add_apply]
  rw [heq]
  exact h1.sub h2

lemma integral_sq_specialTerm [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    {k : ℕ} (hk : 2 ≤ k) :
    ∫ x, (specialTerm fam T k x) ^ 2 ∂μ = 2 * (pSeq k : ℝ) * alphaSeq k ^ 2 := by
  have hdisj : Disjoint ((Finset.Icc 1 (pSeq k)).image Sum.inl)
      ((Finset.Icc 1 (pSeq k)).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, _, h⟩
    cases h
  let s : Finset (ℕ ⊕ ℕ) :=
    ((Finset.Icc 1 (pSeq k)).image Sum.inl).disjUnion ((Finset.Icc 1 (pSeq k)).image Sum.inr) hdisj
  let a : ℕ ⊕ ℕ → ℝ := Sum.elim (fun _ ↦ alphaSeq k) (fun _ ↦ -alphaSeq k)
  let Y : ℕ ⊕ ℕ → X → ℝ :=
    Sum.elim (fun i x ↦ fam.hBar k (T^[i] x)) (fun i x ↦ fam.hBar k (T^[i + dSeq k] x))
  have hterm : ∀ x, specialTerm fam T k x = ∑ p : s, a p.1 * Y p.1 x := by
    intro x
    rw [Finset.sum_coe_sort s (fun p ↦ a p * Y p x),
      specialTerm, blockSum, blockSum, Finset.sum_disjUnion,
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [a, Y, fBar]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [a, Y, fBar]
      rw [← Function.iterate_add_apply, neg_mul]
  have hp_lt_d : pSeq k < dSeq k := pSeq_lt_dSeq hk
  have hind : iIndepFun (fun p : s ↦ Y p.1) μ := by
    have h0 := fam.iIndepFun_of_injOn s (fun _ ↦ k)
      (Sum.elim id (fun i ↦ i + dSeq k)) ?_ ?_
    · convert h0 using 1
      ext p x
      rcases p with ⟨i | i, _⟩ <;> rfl
    · intro p hp
      rcases Finset.mem_disjUnion.mp hp with hp | hp
      · rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
        rw [Finset.mem_Icc] at hi; simp; omega
      · rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
        rw [Finset.mem_Icc] at hi; simp; omega
    · intro p hp q hq hpq
      simp only [Prod.mk.injEq, true_and] at hpq
      rcases Finset.mem_disjUnion.mp hp with hp | hp <;>
        rcases Finset.mem_disjUnion.mp hq with hq | hq
      · rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
        simp only [Sum.elim_inl, id_eq] at hpq; subst hpq; rfl
      · rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
        rw [Finset.mem_Icc] at hi hj; simp only [Sum.elim_inl, id_eq, Sum.elim_inr] at hpq; omega
      · rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
        rw [Finset.mem_Icc] at hi hj; simp only [Sum.elim_inl, id_eq, Sum.elim_inr] at hpq; omega
      · rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
        simp only [Sum.elim_inr, add_left_inj] at hpq; subst hpq; rfl
  have hrad : ∀ p ∈ (Finset.univ : Finset s), IsRademacher (Y p.1) μ := by
    intro p _
    rcases p with ⟨i | i, _⟩ <;> simp [Y, fam.isRademacher_shift hT]
  simp_rw [hterm]
  rw [integral_sq_sum_rademacher hind hrad (fun p : s ↦ a p.1),
    Finset.sum_coe_sort s (fun p ↦ a p ^ 2), Finset.sum_disjUnion,
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  simp [a, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  ring

private lemma four_mul_log2_le_sqrt_of_ge {k : ℕ} (hk : 65536 ≤ k) :
    4 * log2 k ≤ Real.sqrt k := by
  have hk_real : (65536 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq_ge2 : (2 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 16) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (16 : ℝ)) ^ ((1 : ℝ) / 16) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (k : ℝ) ^ ((1 : ℝ) / 16) :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hq7 : (64 : ℝ) ≤ ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 7 := by
    calc (64 : ℝ) = (2 : ℝ) ^ 7 / 2 := by norm_num
      _ ≤ (2 : ℝ) ^ 7 := by norm_num
      _ ≤ ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 7 := by gcongr
  have hlog_le : log2 k ≤ 16 * (k : ℝ) ^ ((1 : ℝ) / 16) := by
    have h16 : log2 ((k : ℝ) ^ ((1 : ℝ) / 16)) = log2 k / 16 := by
      rw [log2_rpow_base (by linarith)]; ring
    have hpos : 0 < (k : ℝ) ^ ((1 : ℝ) / 16) := Real.rpow_pos_of_pos (by linarith) _
    have hlog := log2_le_log2 hpos (by
      set q : ℝ := (k : ℝ) ^ ((1 : ℝ) / 16)
      set y : ℝ := q * Real.log 2
      have hy : 0 ≤ y := mul_nonneg hpos.le log_two_pos.le
      have hsum := Real.sum_le_exp_of_nonneg hy 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
        div_one, zero_add] at hsum
      have hmul : 2 * q ≤ 3 * y := by dsimp [y]; nlinarith [two_thirds_lt_log_two]
      have hsq : 4 * q ^ 2 ≤ 9 * y ^ 2 := by nlinarith
      calc q ≤ 1 + y + y ^ 2 / 2 := by nlinarith [sq_nonneg (2 * q - 3)]
        _ ≤ Real.exp y := hsum
        _ = (2 : ℝ) ^ q := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) q])
    rw [log2_rpow, h16] at hlog
    linarith
  have hpow8 : ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 8 = Real.sqrt k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; norm_num
  have hpos16 : 0 ≤ (k : ℝ) ^ ((1 : ℝ) / 16) := Real.rpow_nonneg (by linarith) _
  calc 4 * log2 k ≤ 64 * (k : ℝ) ^ ((1 : ℝ) / 16) := by linarith
    _ ≤ ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 7 * (k : ℝ) ^ ((1 : ℝ) / 16) :=
        mul_le_mul_of_nonneg_right hq7 hpos16
    _ = ((k : ℝ) ^ ((1 : ℝ) / 16)) ^ 8 := by ring
    _ = Real.sqrt k := hpow8

lemma eLpNorm_specialTerm_le_two_div_sq [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    {k : ℕ} (hk : 65536 ≤ k) :
    eLpNorm (specialTerm fam T k) 2 μ ≤ ENNReal.ofReal (2 / (k : ℝ) ^ 2) := by
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk : 1 ≤ log2 k := by
    rw [← log2_two]; exact log2_le_log2 (by norm_num) (by exact_mod_cast hk2)
  have hp_pos : (0 : ℝ) < pSeq k := Nat.cast_pos.mpr (pSeq_pos hk2)
  have hp_ge_half : (2 : ℝ) ^ Real.sqrt k / 2 ≤ (pSeq k : ℝ) := by
    have hlt : (2 : ℝ) ^ Real.sqrt k - 1 < (pSeq k : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt k := by
      have hsq : (1 : ℝ) ≤ Real.sqrt k := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ k))
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ Real.sqrt k := Real.rpow_le_rpow_of_exponent_le (by norm_num) hsq
    linarith
  have hk4_le_pow : (k : ℝ) ^ 4 ≤ (2 : ℝ) ^ Real.sqrt k := by
    calc (k : ℝ) ^ 4 = ((2 : ℝ) ^ log2 k) ^ 4 := by rw [two_rpow_log2 hk_pos]
      _ = (2 : ℝ) ^ (4 * log2 k) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ Real.sqrt k :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (four_mul_log2_le_sqrt_of_ge hk)
  have hint_sq : ∫ x, (specialTerm fam T k x) ^ 2 ∂μ ≤ (2 / (k : ℝ) ^ 2) ^ 2 := by
    rw [integral_sq_specialTerm fam hT hk2, alphaSeq_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hk2 h)]
    have hprod_eq : 2 * (pSeq k : ℝ) * (1 / ((pSeq k : ℝ) * Real.sqrt ((k : ℝ) * log2 k))) ^ 2 =
        2 / ((pSeq k : ℝ) * ((k : ℝ) * log2 k)) := by
      rw [one_div, inv_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hp_pos.ne']
    rw [hprod_eq]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    calc 2 / ((pSeq k : ℝ) * ((k : ℝ) * log2 k))
        ≤ 2 / (((2 : ℝ) ^ Real.sqrt k / 2) * (1 * 1)) := by
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            exact mul_le_mul hp_ge_half (by nlinarith) (by positivity) (by positivity)
      _ = 4 / (2 : ℝ) ^ Real.sqrt k := by ring
      _ ≤ 4 / (k : ℝ) ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hk4_le_pow
      _ = (2 / (k : ℝ) ^ 2) ^ 2 := by ring
  have hmem := memLp_two_specialTerm fam hT k
  exact eLpNorm_two_le_of_integral_sq_le hmem.aestronglyMeasurable hmem.integrable_sq
    (by positivity) hint_sq

private lemma memLp_two_tsum_of_summable_eLpNorm [IsProbabilityMeasure μ]
    {g : ℕ → X → ℝ} (hg_meas : ∀ k, Measurable (g k))
    (hg_sum : (∑' k, eLpNorm (g k) 2 μ) ≠ ∞) :
    MemLp (fun x ↦ ∑' k, g k x) 2 μ ∧
      Tendsto (fun N : ℕ ↦ eLpNorm ((fun x ↦ ∑' k, g k x) - ∑ k ∈ Finset.range N, g k) 2 μ)
        atTop (nhds 0) := by
  have hlint_lt : ∫⁻ x, ∑' k, ‖g k x‖ₑ ∂μ < ∞ := by
    rw [lintegral_tsum (fun k ↦ (hg_meas k).eNorm.aemeasurable)]
    have hle : ∀ k, ∫⁻ x, ‖g k x‖ₑ ∂μ ≤ eLpNorm (g k) 2 μ := fun k ↦ by
      rw [← eLpNorm_one_eq_lintegral_eNorm (hg_meas k).aestronglyMeasurable]
      exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact (tsum_le_tsum hle).trans_lt (lt_top_iff_ne_top.mpr hg_sum)
  have hae_sum : ∀ᵐ x ∂μ, Summable (fun k ↦ g k x) := by
    have hae_lt : ∀ᵐ x ∂μ, (∑' k, ‖g k x‖ₑ) < ∞ :=
      ae_lt_top (Measurable.tsum fun k ↦ (hg_meas k).eNorm) hlint_lt.ne
    filter_upwards [hae_lt] with x hx
    have hsum_norm : Summable (fun k ↦ (‖g k x‖ₑ).toReal) := ENNReal.summable_toReal hx.ne
    have heq_norm : (fun k ↦ (‖g k x‖ₑ).toReal) = fun k ↦ ‖g k x‖ := by
      ext k; exact toReal_eNorm (g k x)
    rw [heq_norm] at hsum_norm
    exact hsum_norm.of_norm
  have htsum_meas : Measurable (fun x ↦ ∑' k, g k x) :=
    Measurable.tsum hg_meas
  have hbound_tail : ∀ N : ℕ,
      eLpNorm (fun x ↦ (∑' k, g k x) - ∑ k ∈ Finset.range N, g k x) 2 μ ≤
        ∑' k : ℕ, eLpNorm (g (k + N)) 2 μ := by
    intro N
    have hmeas_diff :
        AEStronglyMeasurable (fun x ↦ (∑' k, g k x) - ∑ k ∈ Finset.range N, g k x) μ :=
      Measurable.aestronglyMeasurable
        (htsum_meas.sub (Finset.measurable_sum (Finset.range N) fun k _ ↦ hg_meas k))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hmeas_diff]
    simp_rw [ENNReal.toReal_ofNat]
    have hae_lim : ∀ᵐ x ∂μ,
        Tendsto (fun M : ℕ ↦
          ‖(∑ k ∈ Finset.range (M + N), g k x) - ∑ k ∈ Finset.range N, g k x‖ₑ ^ (2 : ℝ))
          atTop (nhds (‖(∑' k, g k x) - ∑ k ∈ Finset.range N, g k x‖ₑ ^ (2 : ℝ))) := by
      filter_upwards [hae_sum] with x hx
      have ht := hx.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
      have hsub := ht.sub_const (∑ k ∈ Finset.range N, g k x)
      exact (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
        (continuous_eNorm.continuousAt.tendsto.comp hsub)
    have hliminf : ∫⁻ x, ‖(∑' k, g k x) - ∑ k ∈ Finset.range N, g k x‖ₑ ^ (2 : ℝ) ∂μ ≤
        liminf (fun M : ℕ ↦
          ∫⁻ x, ‖(∑ k ∈ Finset.range (M + N), g k x) - ∑ k ∈ Finset.range N, g k x‖ₑ ^ (2 : ℝ) ∂μ)
          atTop := by
      have h1 :
          ∫⁻ x, liminf (fun M : ℕ ↦
            ‖(∑ k ∈ Finset.range (M + N), g k x) - ∑ k ∈ Finset.range N, g k x‖ₑ ^ (2 : ℝ))
            atTop ∂μ ≤
          liminf (fun M : ℕ ↦
            ∫⁻ x, ‖(∑ k ∈ Finset.range (M + N), g k x) - ∑ k ∈ Finset.range N, g k x‖ₑ ^ (2 : ℝ) ∂μ)
            atTop :=
        lintegral_liminf_le' (μ := μ) (f := fun M : ℕ ↦ fun x ↦
          ‖(∑ k ∈ Finset.range (M + N), g k x) - ∑ k ∈ Finset.range N, g k x‖ₑ ^ (2 : ℝ))
          (fun M : ℕ ↦ (((Finset.measurable_sum (Finset.range (M + N)) fun k _ ↦ hg_meas k).sub
            (Finset.measurable_sum (Finset.range N) fun k _ ↦ hg_meas k)).eNorm.pow_const
            (2 : ℝ)).aemeasurable)
      refine (lintegral_congr_ae ?_).le.trans h1
      filter_upwards [hae_lim] with x hx
      exact hx.liminf_eq.symm
    have hstep_M : ∀ M : ℕ,
        ∫⁻ x, ‖(∑ k ∈ Finset.range (M + N), g k x) - ∑ k ∈ Finset.range N, g k x‖ₑ ^ (2 : ℝ) ∂μ ≤
          (∑' k : ℕ, eLpNorm (g (k + N)) 2 μ) ^ (2 : ℝ) := by
      intro M
      have heq_sum : ∀ x,
          (∑ k ∈ Finset.range (M + N), g k x) - ∑ k ∈ Finset.range N, g k x =
            (∑ k ∈ Finset.range M, g (k + N)) x := by
        intro x
        rw [add_comm M N, Finset.sum_range_add, add_sub_cancel_left, Finset.sum_apply]
        simp_rw [add_comm N]
      simp_rw [heq_sum]
      have hlp : eLpNorm (∑ k ∈ Finset.range M, g (k + N)) 2 μ ≤
          ∑ k ∈ Finset.range M, eLpNorm (g (k + N)) 2 μ :=
        eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hlp_tsum : ∑ k ∈ Finset.range M, eLpNorm (g (k + N)) 2 μ ≤
          ∑' k : ℕ, eLpNorm (g (k + N)) 2 μ :=
        sum_le_tsum _
      have hrpow := ENNReal.rpow_le_rpow (hlp.trans hlp_tsum) (by norm_num : (0 : ℝ) ≤ 2)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
        (Finset.aestronglyMeasurable_sum _ fun k _ ↦
          (hg_meas (k + N)).aestronglyMeasurable)] at hrpow
      simp only [ENNReal.toReal_ofNat] at hrpow
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one] at hrpow
    have hlim_le :
        liminf (fun M : ℕ ↦
          ∫⁻ x, ‖(∑ k ∈ Finset.range (M + N), g k x) - ∑ k ∈ Finset.range N, g k x‖ₑ ^ (2 : ℝ) ∂μ)
          atTop ≤ (∑' k : ℕ, eLpNorm (g (k + N)) 2 μ) ^ (2 : ℝ) :=
      liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hstep_M))
    calc (∫⁻ x, ‖(∑' k, g k x) - ∑ k ∈ Finset.range N, g k x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ ((∑' k : ℕ, eLpNorm (g (k + N)) 2 μ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow (hliminf.trans hlim_le) (by norm_num)
      _ = ∑' k : ℕ, eLpNorm (g (k + N)) 2 μ := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hbound_tail' : ∀ N : ℕ,
      eLpNorm ((fun x ↦ ∑' k, g k x) - ∑ k ∈ Finset.range N, g k) 2 μ ≤
        ∑' k : ℕ, eLpNorm (g (k + N)) 2 μ := by
    intro N
    have h1 : ((fun x ↦ ∑' k, g k x) - ∑ k ∈ Finset.range N, g k) =
        fun x ↦ (∑' k, g k x) - ∑ k ∈ Finset.range N, g k x := by
      ext x; simp
    rw [h1]
    exact hbound_tail N
  have hmem0 : MemLp (fun x ↦ ∑' k, g k x) 2 μ := by
    have h0 := hbound_tail 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, add_zero] at h0
    exact h0.trans_lt (lt_top_iff_ne_top.mpr hg_sum)
  refine ⟨hmem0, ?_⟩
  have htend_tail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, eLpNorm (g (k + N)) 2 μ) atTop (nhds 0) :=
    ENNReal.tendsto_sum_nat_add (fun k ↦ eLpNorm (g k) 2 μ) hg_sum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_tail
    (fun _ ↦ bot_le) hbound_tail'

lemma tsum_eLpNorm_specialTerm_ne_top [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) :
    (∑' k : ℕ, eLpNorm (fun x ↦ if 2 ≤ k then specialTerm fam T k x else 0) 2 μ) ≠ ∞ := by
  let g : ℕ → X → ℝ := fun k x ↦ if 2 ≤ k then specialTerm fam T k x else 0
  let N₀ : ℕ := 2 ^ 16
  have hN₀_ge : 65536 ≤ N₀ := by dsimp [N₀]; norm_num
  have hfin : ∀ k : ℕ, eLpNorm (g k) 2 μ ≠ ∞ := by
    intro k
    dsimp [g]
    split_ifs
    · exact (memLp_two_specialTerm fam hT k).ne
    · simp
  let u : ℕ → ℝ := fun k ↦ 2 / ((k + N₀ - 1 : ℕ) : ℝ) - 2 / ((k + N₀ : ℕ) : ℝ)
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := by
    intro k
    dsimp [u]
    set a : ℝ := ((k + N₀ - 1 : ℕ) : ℝ)
    set b : ℝ := ((k + N₀ : ℕ) : ℝ)
    have ha_pos : 0 < a := by
      dsimp [a]; exact Nat.cast_pos.mpr (by omega)
    have hab : a ≤ b := by
      dsimp [a, b]; exact_mod_cast (show k + N₀ - 1 ≤ k + N₀ by omega)
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) ha_pos hab
    linarith
  have hu_sum : Summable u := by
    refine summable_of_sum_range_le (c := 2) hu_nonneg fun M ↦ ?_
    have htel : ∑ k ∈ Finset.range M, u k =
        2 / ((0 + N₀ - 1 : ℕ) : ℝ) - 2 / ((M + N₀ - 1 : ℕ) : ℝ) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [u]
        have h1 : ((M + 1 + N₀ - 1 : ℕ) : ℝ) = ((M + N₀ : ℕ) : ℝ) := by
          exact_mod_cast (show M + 1 + N₀ - 1 = M + N₀ by omega)
        rw [h1]
        ring
    rw [htel]
    have h0_le : 2 / ((0 + N₀ - 1 : ℕ) : ℝ) ≤ 2 := by
      refine div_le_self (by norm_num) ?_
      exact_mod_cast (show 1 ≤ 0 + N₀ - 1 by omega)
    have hM_nn : 0 ≤ 2 / ((M + N₀ - 1 : ℕ) : ℝ) := by positivity
    linarith
  have htail_le : ∀ k : ℕ, (eLpNorm (g (k + N₀)) 2 μ).toReal ≤ u k := by
    intro k
    have hkN : 65536 ≤ k + N₀ := le_trans hN₀_ge (Nat.le_add_left N₀ k)
    have hk2 : 2 ≤ k + N₀ := le_trans (by norm_num : 2 ≤ 65536) hkN
    have hgk : g (k + N₀) = specialTerm fam T (k + N₀) := by ext x; simp [g, hk2]
    rw [hgk]
    refine ENNReal.toReal_le_of_le_ofReal (hu_nonneg k) ?_
    refine (eLpNorm_specialTerm_le_two_div_sq fam hT hkN).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [u]
    set a : ℝ := ((k + N₀ - 1 : ℕ) : ℝ)
    set b : ℝ := ((k + N₀ : ℕ) : ℝ)
    have ha_pos : 0 < a := by
      dsimp [a]; exact Nat.cast_pos.mpr (by omega)
    have hb_eq : b = a + 1 := by
      dsimp [a, b]
      exact_mod_cast (show k + N₀ = (k + N₀ - 1) + 1 by omega)
    have hdiff_eq : 2 / a - 2 / b = 2 / (a * b) := by
      rw [hb_eq]
      field_simp [ha_pos.ne', (by linarith : a + 1 ≠ 0)]
      ring
    rw [hdiff_eq]
    have hab : a ≤ b := by linarith
    have hab_sq : a * b ≤ b ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hab (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hab_sq
  have htail_real_sum : Summable (fun k : ℕ ↦ (eLpNorm (g (k + N₀)) 2 μ).toReal) :=
    Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) htail_le hu_sum
  have hfull_real_sum : Summable (fun k : ℕ ↦ (eLpNorm (g k) 2 μ).toReal) :=
    (summable_nat_add_iff N₀).mp htail_real_sum
  have htsum_eq : ∑' k : ℕ, eLpNorm (g k) 2 μ =
      ENNReal.ofReal (∑' k : ℕ, (eLpNorm (g k) 2 μ).toReal) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hfull_real_sum]
    refine tsum_congr fun k ↦ ?_
    exact (ENNReal.ofReal_toReal (hfin k)).symm
  change ∑' k : ℕ, eLpNorm (g k) 2 μ ≠ ∞
  rw [htsum_eq]
  exact ENNReal.ofReal_ne_top

/-- **Proposition 2.1** (`\label{prop: ...}`, Section 2, line 206): `specialFunRaw`
(`F_raw = ∑_{k=2}^∞ f_k`) and `specialFun` (`f = (1/σ) ∑_{k=2}^∞ f_k`) belong to `L²(X, μ)`. -/
theorem memLp_specialFunRaw_two [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) :
    MemLp (specialFunRaw fam T) 2 μ := by
  let g : ℕ → X → ℝ := fun k x ↦ if 2 ≤ k then specialTerm fam T k x else 0
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ by
    dsimp [g]; split_ifs
    · exact measurable_specialTerm fam hT.measurable k
    · exact measurable_const
  exact (memLp_two_tsum_of_summable_eLpNorm hg_meas
    (tsum_eLpNorm_specialTerm_ne_top fam hT)).1

theorem memLp_specialFun_two [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) :
    MemLp (specialFun fam T) 2 μ :=
  (memLp_specialFunRaw_two fam hT).const_mul (1 / sigma)

end SpecialFunction

/-! ### 3. Independent Approximation `Z_j` and Claim 2.4 -/

section IndependentZ

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- Upper cutoff `(j + 1)^2 + 2` for `k` satisfying `p_k ≤ j`. -/
@[expose] def kUpperBound (j : ℕ) : ℕ := (j + 1) ^ 2 + 2

lemma kUpperBound_def (j : ℕ) : kUpperBound j = (j + 1) ^ 2 + 2 := rfl

lemma k_le_kUpperBound_of_pSeq_le {j k : ℕ} (hp : pSeq k ≤ j) : k ≤ kUpperBound j := by
  have hlt := (pSeq_le_iff.mp hp).le
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ j + 1)
  have hlog_le : log2 ((j : ℝ) + 1) ≤ (j : ℝ) + 1 := by
    set x : ℝ := (j : ℝ) + 1
    have hx : 0 < x := by linarith
    have hlogx : log2 x ≤ (2 : ℝ) ^ log2 x := by
      by_cases h0 : 0 ≤ log2 x
      · set y : ℝ := log2 x * Real.log 2
        have hy : 0 ≤ y := mul_nonneg h0 log_two_pos.le
        have hsum := Real.sum_le_exp_of_nonneg hy 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
          Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
          div_one, zero_add] at hsum
        have hcomm : Real.log 2 * log2 x = y := mul_comm _ _
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (log2 x), hcomm]
        have hmul : 2 * log2 x ≤ 3 * y := by dsimp [y]; nlinarith [two_thirds_lt_log_two]
        have hsq : 4 * (log2 x) ^ 2 ≤ 9 * y ^ 2 := by nlinarith
        nlinarith [sq_nonneg (2 * log2 x - 3)]
      · linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (log2 x)]
    rwa [two_rpow_log2 hx] at hlogx
  have hpos0 : 0 ≤ log2 ((j : ℝ) + 1) := log2_nonneg hj1
  have hk_real : (k : ℝ) ≤ ((kUpperBound j : ℕ) : ℝ) := by
    dsimp [kUpperBound]
    push_cast
    nlinarith
  exact_mod_cast hk_real

/-- Independent approximating random variables (Section 2.1, line 235):
`Z_j = ∑_{k : p_k ≤ j ≤ d_k} p_k (U^j f̄_k - U^{j + d_k} f̄_k)`. -/
@[expose] def indepZ (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (j : ℕ) (x : X) : ℝ :=
  ∑ k ∈ (Finset.Icc 2 (kUpperBound j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
    (pSeq k : ℝ) * (fBar fam k (T^[j] x) - fBar fam k (T^[j + dSeq k] x))

lemma indepZ_eq_sum_aSeq (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (j : ℕ) (x : X) :
    indepZ fam T j x =
      ∑ k ∈ (Finset.Icc 2 (kUpperBound j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
        aSeq k * (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x)) := by
  unfold indepZ fBar
  simp_rw [aSeq_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

lemma measurable_indepZ (fam : KosloffVolnyRademacherFamily T μ) (hT : Measurable T) (j : ℕ) :
    Measurable (indepZ fam T j) := by
  unfold indepZ fBar
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact measurable_const.mul
    ((measurable_const.mul ((fam.measurable_hBar k).comp (hT.iterate j))).sub
      (measurable_const.mul ((fam.measurable_hBar k).comp (hT.iterate (j + dSeq k)))))

/-- **Claim 2.4** (Section 2.1, lines 237–248): `(Z_j)_{j=1}^∞` (and indeed `(Z_j)_{j : ℕ}`) is a
sequence of mutually independent random variables. -/
theorem iIndepFun_indepZ [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : Measurable T) :
    iIndepFun (indepZ fam T) μ := by
  let Idx := (k : ℕ) × Fin (2 * dSeq k + pSeq k + 1)
  let Kset : ℕ → Finset ℕ := fun j ↦
    (Finset.Icc 2 (kUpperBound j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k)
  let mk1 : (j k : ℕ) → j ≤ dSeq k → Idx := fun j k hjd ↦
    ⟨k, ⟨j, by omega⟩⟩
  let mk2 : (j k : ℕ) → j ≤ dSeq k → Idx := fun j k hjd ↦
    ⟨k, ⟨j + dSeq k, by omega⟩⟩
  let blk : ℕ → Finset Idx := fun j ↦
    (Kset j).attach.biUnion fun k ↦
      {mk1 j k.1 (Finset.mem_filter.mp k.2).2.2, mk2 j k.1 (Finset.mem_filter.mp k.2).2.2}
  have hdisj : Pairwise (Disjoint on blk) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [blk, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hp₁ hp₂
    rcases hp₁ with ⟨⟨k₁, hk₁⟩, hp₁ | hp₁⟩ <;>
      rcases hp₂ with ⟨⟨k₂, hk₂⟩, hp₂ | hp₂⟩ <;>
      simp only [mk1, mk2] at hp₁ hp₂
    · have ht1 : p.2.1 = j₁ := by simpa using congrArg (fun z : Idx ↦ z.2.1) hp₁
      have ht2 : p.2.1 = j₂ := by simpa using congrArg (fun z : Idx ↦ z.2.1) hp₂
      exact hne (ht1.symm.trans ht2)
    · have hk_eq : k₁ = k₂ := congrArg Sigma.fst (hp₁.symm.trans hp₂)
      subst hk_eq
      have ht1 : p.2.1 = j₁ := by simpa using congrArg (fun z : Idx ↦ z.2.1) hp₁
      have ht2 : p.2.1 = j₂ + dSeq k₁ := by simpa using congrArg (fun z : Idx ↦ z.2.1) hp₂
      have hk₁' := (Finset.mem_filter.mp hk₁).2
      have hk₂' := (Finset.mem_filter.mp hk₂).2
      have hk_ge : 2 ≤ k₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
      have hp_pos : 1 ≤ pSeq k₁ := pSeq_pos hk_ge
      omega
    · have hk_eq : k₁ = k₂ := congrArg Sigma.fst (hp₁.symm.trans hp₂)
      subst hk_eq
      have ht1 : p.2.1 = j₁ + dSeq k₁ := by simpa using congrArg (fun z : Idx ↦ z.2.1) hp₁
      have ht2 : p.2.1 = j₂ := by simpa using congrArg (fun z : Idx ↦ z.2.1) hp₂
      have hk₁' := (Finset.mem_filter.mp hk₁).2
      have hk₂' := (Finset.mem_filter.mp hk₂).2
      have hk_ge : 2 ≤ k₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
      have hp_pos : 1 ≤ pSeq k₁ := pSeq_pos hk_ge
      omega
    · have hk_eq : k₁ = k₂ := congrArg Sigma.fst (hp₁.symm.trans hp₂)
      subst hk_eq
      have ht1 : p.2.1 = j₁ + dSeq k₁ := by simpa using congrArg (fun z : Idx ↦ z.2.1) hp₁
      have ht2 : p.2.1 = j₂ + dSeq k₁ := by simpa using congrArg (fun z : Idx ↦ z.2.1) hp₂
      exact hne (by omega)
  let Z0 : Idx → X → ℝ := fun p ↦ fam.hBar p.1 ∘ T^[p.2.1]
  have hZ0_meas : ∀ p : Idx, AEMeasurable (Z0 p) μ := fun p ↦
    (fam.measurable_shift hT p.1 p.2.1).aemeasurable
  have hblk_ind : iIndepFun (fun (j : ℕ) (x : X) (p : blk j) ↦ Z0 p.1 x) μ :=
    fam.iIndepFun_hBar_shift.finsets_comp hZ0_meas blk hdisj
  let φ : (j : ℕ) → (blk j → ℝ) → ℝ := fun j vals ↦
    ∑ k ∈ (Kset j).attach,
      (pSeq k.1 : ℝ) * alphaSeq k.1 *
        (vals ⟨mk1 j k.1 (Finset.mem_filter.mp k.2).2.2,
          Finset.mem_biUnion (s := (Kset j).attach) |>.mpr
            ⟨k, Finset.mem_attach _ k, Finset.mem_insert_self _ _⟩⟩ -
         vals ⟨mk2 j k.1 (Finset.mem_filter.mp k.2).2.2,
          Finset.mem_biUnion (s := (Kset j).attach) |>.mpr
            ⟨k, Finset.mem_attach _ k,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩)
  have hφ_meas : ∀ j : ℕ, Measurable (φ j) := fun j ↦
    Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have hcomp : (fun j : ℕ ↦ φ j ∘ (fun x (p : blk j) ↦ Z0 p.1 x)) = indepZ fam T := by
    ext j x
    dsimp [φ, Z0, mk1, mk2, indepZ, fBar, Kset]
    rw [← Finset.sum_attach (s := Kset j)
      (f := fun k ↦ (pSeq k : ℝ) * (alphaSeq k * fam.hBar k (T^[j] x) -
        alphaSeq k * fam.hBar k (T^[j + dSeq k] x)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [← hcomp]
  exact hblk_ind.comp φ hφ_meas

end IndependentZ

end Papers.arxiv_2610_22073
