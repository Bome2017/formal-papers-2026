module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Jim de Groot, Lawrence
   S. Moss, "Modal Measurable Logics via a Modal Loomis-Sikorski Representation Theorem",
   arXiv:2606.31862, https://arxiv.org/abs/2606.31862, DOI: https://doi.org/10.4204/EPTCS.447.9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2606_31862.ModalMeasurableSpaces

/-!
# Marked Modal Measurable Spaces, Measure-Preserving Systems, and Soundness of $\mathsf{MLS}$

This module formalizes marked modal measurable spaces (`mmm`-spaces)
$\mathfrak{F} = (X, R, \Sigma, N)$, their complex measurable $\sigma$-modal algebras
$\mathfrak{F}^\dagger = (\Sigma, \ddiamond)/N$, measure-preserving dynamical systems and the
concrete Bernoulli map $x \mapsto 2x \bmod 1$ on $[0, 1]$ with Lebesgue measure, quotient truth
sets $\llbracket \varphi \rrbracket^{\mathfrak{M}}_N$, and soundness of
$\mathsf{MLS} \oplus \mathrm{Ax}$ with respect to $\mathtt{MMM}(\mathrm{Ax})$.

## Main declarations

- `MarkedModalMeasurableSpace`, `MarkedModalMeasurableSpace.ComplexAlgebra`,
  `MarkedModalMeasurableSpace.instMeasurableSigmaModalAlgebra`: marked modal measurable spaces
  and their complex measurable $\sigma$-modal algebras.
- `MarkedModalMeasurableSpace.ofMeasurePreserving`: `mmm`-spaces induced by measure-preserving
  transformations on measurable spaces.
- `bernoulliMap`, `measurePreserving_bernoulliMap`, `bernoulliMMMSpace`,
  `nontrivial_complexAlgebra_bernoulliMMMSpace`: the Bernoulli doubling map on `[0, 1]` with
  Lebesgue measure as an `mmm`-space with nontrivial complex algebra.
- `MarkedModalMeasurableModel`, `markedTruthSet`, `markedTruthSet_eq_eval`: `mmm`-models and
  quotient truth sets.
- `MMMValidOn`, `mmmValidOn_iff_compl_mem_nullIdeal`, `MMMSetValidOn`, `MMMValid`,
  `mmmValidOn_iff_algValid_complexAlgebra`: semantic validity on `mmm`-spaces and its equivalence
  with algebraic validity in $\mathfrak{F}^\dagger$.
- `mls_sound_mmm`: soundness of $\mathsf{MLS} \oplus \mathrm{Ax}$ with respect to
  $\mathtt{MMM}(\mathrm{Ax})$.

## Source correspondence

- `aiml.tex` (Section 6):
  - Definition 6.1 (`aiml.tex:753-769`): `MarkedModalMeasurableSpace`,
    `MarkedModalMeasurableSpace.ComplexAlgebra`,
    `MarkedModalMeasurableSpace.instMeasurableSigmaModalAlgebra`.
  - Example 6.2 (`bernoulli`, `aiml.tex:775-793`):
    `MarkedModalMeasurableSpace.ofMeasurePreserving`, `bernoulliMap`,
    `measurePreserving_bernoulliMap`, `bernoulliMMMSpace`.
  - Definition 6.3 (`aiml.tex:795-810`): `MarkedModalMeasurableModel`, `markedTruthSet`,
    `MMMValidOn`, `mmmValidOn_iff_compl_mem_nullIdeal`, `MMMSetValidOn`, `MMMValid`.
  - Theorem 6.4 (`thm:mls-sound`, `aiml.tex:812-825`): `mls_sound_mmm`.

## Formalization Notes

- Definition 6.1 (`aiml.tex:759-765`): the paper states
  $\bigcap_{n \in \omega} a_n \in N \implies \bigcap_{n \in \omega} \ddiamond a_n \in N$ for all
  countable collections $(a_n)_{n \in \omega}$ without explicitly restricting to descending chains
  $a_0 \supseteq a_1 \supseteq \cdots$ (as in Definition 4.1). Restricting `cinf_diamond_mem` to
  antitone sequences (`Antitone a`) is both necessary and sufficient for
  $\mathfrak{F}^\dagger = (\Sigma, \ddiamond)/N$ to be a measurable $\sigma$-modal algebra and
  holds for the canonical Baire `mmm`-space of every measurable $\sigma$-modal algebra. See
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped symmDiff unitInterval
open MeasureTheory Set PaperLib

namespace Papers.arxiv_2606_31862

/-! ### Marked modal measurable spaces (`mmm`-spaces) -/

/-- A *marked modal measurable space* (`mmm`-space) $\mathfrak{F} = (X, R, \Sigma, N)$ consists of
a modal measurable space $(X, R, \Sigma)$ together with a modal $\sigma$-ideal $N$ on
$(\Sigma, \ddiamond)$ such that for every countable descending chain
$a_0 \supseteq a_1 \supseteq \cdots$ in $\Sigma$,
$\bigcap_{n \in \mathbb{N}} a_n \in N \implies \bigcap_{n \in \mathbb{N}} \ddiamond a_n \in N$. -/
structure MarkedModalMeasurableSpace where
  /-- Underlying modal measurable space $(X, R, \Sigma)$. -/
  space : ModalMeasurableSpace
  /-- Designated modal $\sigma$-ideal $N$ of null sets on $\mathfrak{F}^+$. -/
  nullIdeal : ModalSigmaIdeal space.field
  /-- Countable-intersection diamond preservation along descending chains modulo $N$. -/
  cinf_diamond_mem : ∀ a : ℕ → space.field,
    Antitone a →
    SigmaBooleanAlgebra.cinf a ∈ nullIdeal.carrier →
      SigmaBooleanAlgebra.cinf (fun n ↦ ModalAlgebra.diamond (a n)) ∈ nullIdeal.carrier

namespace MarkedModalMeasurableSpace

/-- The *complex algebra* $\mathfrak{F}^\dagger = (\Sigma, \ddiamond) / N$ of an `mmm`-space. -/
abbrev ComplexAlgebra (F : MarkedModalMeasurableSpace) : Type :=
  F.nullIdeal.toIdeal.BooleanQuotient

/-- The complex algebra $\mathfrak{F}^\dagger$ of any marked modal measurable space carries a
canonical `MeasurableSigmaModalAlgebra` structure. -/
noncomputable instance instMeasurableSigmaModalAlgebra (F : MarkedModalMeasurableSpace) :
    MeasurableSigmaModalAlgebra F.ComplexAlgebra where
  __ := F.nullIdeal.instSigmaModalAlgebraBooleanQuotient
  cinf_diamond_eq_bot_of_antitone q hanti hbot := by
    let toQ : F.ComplexAlgebra → Quotient F.nullIdeal.toIdeal.symmDiffSetoid := id
    let b : ℕ → F.space.field := fun n ↦ Quotient.out (toQ (q n))
    let a : ℕ → F.space.field :=
      Nat.rec (motive := fun _ ↦ F.space.field) (b 0) fun n ih ↦ ih ⊓ b (n + 1)
    have ha_anti : Antitone a := antitone_nat_of_succ_le fun _ ↦ inf_le_left
    have ha_mk : ∀ n : ℕ, F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient (a n) = q n := by
      intro n
      induction n with
      | zero => exact Quotient.out_eq (toQ (q 0))
      | succ n ih =>
        have hb_mk :
            F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient (b (n + 1)) = q (n + 1) :=
          Quotient.out_eq (toQ (q (n + 1)))
        change F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient (a n ⊓ b (n + 1)) = q (n + 1)
        rw [map_inf, ih, hb_mk, inf_eq_right.mpr (hanti (Nat.le_succ n))]
    have hcinf_mk :
        F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient (SigmaBooleanAlgebra.cinf a) = ⊥ := by
      rw [map_cinf]
      have hfn : (fun n ↦ F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient (a n)) = q :=
        funext ha_mk
      rw [hfn]
      exact hbot
    have hcinf_null : SigmaBooleanAlgebra.cinf a ∈ F.nullIdeal.carrier := by
      have hrel := Quotient.exact
        (hcinf_mk.trans (map_bot F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient).symm)
      change (SigmaBooleanAlgebra.cinf a ∆ (⊥ : F.space.field)) ∈ F.nullIdeal.carrier at hrel
      rwa [symmDiff_bot] at hrel
    have hdiam_null :
        SigmaBooleanAlgebra.cinf (fun n ↦ ModalAlgebra.diamond (a n)) ∈ F.nullIdeal.carrier :=
      F.cinf_diamond_mem a ha_anti hcinf_null
    have hdiam_mk :
        F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient
          (SigmaBooleanAlgebra.cinf (fun n ↦ ModalAlgebra.diamond (a n))) = ⊥ := by
      rw [← map_bot F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient]
      apply @Quotient.sound F.space.field F.nullIdeal.toIdeal.symmDiffSetoid
      change (SigmaBooleanAlgebra.cinf (fun n ↦ ModalAlgebra.diamond (a n)) ∆
        (⊥ : F.space.field)) ∈ F.nullIdeal.carrier
      rwa [symmDiff_bot]
    have hq_eq : q = fun n ↦ F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient (a n) :=
      funext fun n ↦ (ha_mk n).symm
    rw [hq_eq]
    calc SigmaBooleanAlgebra.cinf
          (fun n ↦ ModalAlgebra.diamond (F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient (a n)))
        = SigmaBooleanAlgebra.cinf
            (fun n ↦
              F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient (ModalAlgebra.diamond (a n))) := by
          refine SigmaBooleanAlgebra.cinf_congr fun n ↦ ?_
          exact (F.nullIdeal.mkBooleanQuotient_diamond (a n)).symm
      _ = F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient
            (SigmaBooleanAlgebra.cinf (fun n ↦ ModalAlgebra.diamond (a n))) :=
          (map_cinf F.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient _).symm
      _ = ⊥ := hdiam_mk

/-! ### Measure-preserving transformations and the Bernoulli map (Example 6.2) -/

/-- For the graph relation $R_f = \{(x, y) \mid f(x) = y\}$, the modal diamond operator coincides
with preimage under $f$: $\ddiamond s = f^{-1}(s)$. -/
@[simp]
lemma diamondRel_graph_eq_preimage {X : Type*} (f : X → X) (s : Set X) :
    KripkeFrame.diamondRel (fun x y ↦ f x = y) s = f ⁻¹' s := by
  ext x
  simp [KripkeFrame.mem_diamondRel_iff]

/-- **Example 6.2**: Any measurable space $(X, \Sigma)$ equipped with a measure $\mu$ and a
measure-preserving transformation $f : X \to X$ induces a marked modal measurable space
$(X, R_f, \Sigma, N_\mu)$ where $x R_f y \iff f(x) = y$ and $N_\mu$ is the $\sigma$-ideal of
$\mu$-null measurable sets. -/
def ofMeasurePreserving {X : Type} (m : MeasurableSpace X) (μ : Measure X)
    (f : X → X) (hf : MeasurePreserving f μ μ) : MarkedModalMeasurableSpace where
  space :=
    { Carrier := X
      rel := fun x y ↦ f x = y
      field := ModalSigmaField.ofMeasurableSpace m fun s hs ↦ by
        rw [diamondRel_graph_eq_preimage]
        exact hf.measurable hs }
  nullIdeal :=
    { carrier := {s | μ s.1 = 0}
      lower' := fun {_ _} hle ht ↦ measure_mono_null (fun _ hx ↦ hle hx) ht
      nonempty' := ⟨⊥, measure_empty⟩
      directed' := fun s₁ hs₁ s₂ hs₂ ↦
        ⟨s₁ ⊔ s₂, measure_union_null hs₁ hs₂, le_sup_left, le_sup_right⟩
      csup_mem' := fun s hs ↦ measure_iUnion_null hs
      diamond_mem' := fun s hs ↦ by
        change μ ((ModalAlgebra.diamond s).1) = 0
        rw [ModalSigmaField.coe_diamond, diamondRel_graph_eq_preimage]
        exact hf.preimage_null hs }
  cinf_diamond_mem := fun a _ ha ↦ by
    change μ ((SigmaBooleanAlgebra.cinf (fun n ↦ ModalAlgebra.diamond (a n))).1) = 0
    rw [ModalSigmaField.coe_cinf]
    simp_rw [ModalSigmaField.coe_diamond, diamondRel_graph_eq_preimage]
    rw [← Set.preimage_iInter]
    change μ ((SigmaBooleanAlgebra.cinf a).1) = 0 at ha
    rw [ModalSigmaField.coe_cinf] at ha
    exact hf.preimage_null ha

@[simp]
lemma mem_nullIdeal_ofMeasurePreserving_iff {X : Type} (m : MeasurableSpace X) (μ : Measure X)
    (f : X → X) (hf : MeasurePreserving f μ μ) (s : (ofMeasurePreserving m μ f hf).space.field) :
    s ∈ (ofMeasurePreserving m μ f hf).nullIdeal ↔ μ s.1 = 0 :=
  Iff.rfl

end MarkedModalMeasurableSpace

/-- The Bernoulli doubling map $f(x) = 2x \bmod 1$ on the unit interval $I = [0, 1]$, defined as
$2x$ for $x < 1/2$ and $2x - 1$ for $x \ge 1/2$. -/
noncomputable def bernoulliMap (x : I) : I :=
  if h : (x : ℝ) < 1 / 2 then
    ⟨2 * (x : ℝ), ⟨by linarith [x.2.1], by linarith⟩⟩
  else
    ⟨2 * (x : ℝ) - 1, ⟨by linarith [not_lt.mp h], by linarith [x.2.2]⟩⟩

lemma coe_bernoulliMap (x : I) :
    (bernoulliMap x : ℝ) = if (x : ℝ) < 1 / 2 then 2 * (x : ℝ) else 2 * (x : ℝ) - 1 := by
  unfold bernoulliMap
  split_ifs <;> rfl

/-- The Bernoulli map $x \mapsto 2x \bmod 1$ on $[0, 1]$ is Borel measurable. -/
theorem measurable_bernoulliMap : Measurable bernoulliMap := by
  rw [← unitInterval.measurableEmbedding_coe.measurable_comp_iff]
  have hcomp : ((↑) : I → ℝ) ∘ bernoulliMap =
      fun x : I ↦ if (x : ℝ) < 1 / 2 then 2 * (x : ℝ) else 2 * (x : ℝ) - 1 :=
    funext coe_bernoulliMap
  rw [hcomp]
  exact Measurable.ite
    (measurableSet_lt measurable_subtype_coe measurable_const)
    (measurable_const.mul measurable_subtype_coe)
    ((measurable_const.mul measurable_subtype_coe).sub measurable_const)

/-- **Example 6.2**: The Bernoulli map $x \mapsto 2x \bmod 1$ preserves Lebesgue measure on
the unit interval $I = [0, 1]$. -/
theorem measurePreserving_bernoulliMap : MeasurePreserving bernoulliMap volume volume where
  measurable := measurable_bernoulliMap
  map_eq := by
    ext s hs
    rw [Measure.map_apply measurable_bernoulliMap hs]
    let A : Set I := {x : I | (x : ℝ) < 1 / 2} ∩ bernoulliMap ⁻¹' s
    let B : Set I := {x : I | 1 / 2 ≤ (x : ℝ)} ∩ bernoulliMap ⁻¹' s
    have hsplit : bernoulliMap ⁻¹' s = A ∪ B := by
      ext x
      simp only [A, B, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hx ↦ (lt_or_ge (x : ℝ) (1 / 2)).imp (fun h ↦ ⟨h, hx⟩) (fun h ↦ ⟨h, hx⟩),
        fun h ↦ h.elim (fun hx ↦ hx.2) (fun hx ↦ hx.2)⟩
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
      have h1 : (x : ℝ) < 1 / 2 := hxA.1
      have h2 : 1 / 2 ≤ (x : ℝ) := hxB.1
      linarith
    have hB_meas : MeasurableSet B :=
      (measurableSet_le measurable_const measurable_subtype_coe).inter
        (measurable_bernoulliMap hs)
    rw [hsplit, measure_union hdisj hB_meas, unitInterval.volume_apply, unitInterval.volume_apply,
      unitInterval.volume_apply]
    let E : Set ℝ := Subtype.val '' s
    have hE_meas : MeasurableSet E :=
      unitInterval.measurableEmbedding_coe.measurableSet_image.mpr hs
    have hB_img : Subtype.val '' B = (2 * ·) ⁻¹' ((· - 1) ⁻¹' E) := by
      ext u
      simp only [B, E, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨x, ⟨hx1, hxs⟩, rfl⟩
        refine ⟨bernoulliMap x, hxs, ?_⟩
        rw [coe_bernoulliMap]
        split_ifs with hlt
        · linarith
        · rfl
      · rintro ⟨y, hys, hyu⟩
        have hu1 : 1 / 2 ≤ u := by linarith [y.2.1]
        have hu2 : u ≤ 1 := by linarith [y.2.2]
        let x : I := ⟨u, ⟨by linarith, hu2⟩⟩
        have hbx : bernoulliMap x = y := by
          apply Subtype.ext
          rw [coe_bernoulliMap]
          split_ifs with hlt
          · linarith
          · exact hyu.symm
        have hx_mem : x ∈ bernoulliMap ⁻¹' s := by
          change bernoulliMap x ∈ s
          rwa [hbx]
        exact ⟨x, ⟨hu1, hx_mem⟩, rfl⟩
    let E₁ : Set ℝ := (2 * ·) ⁻¹' E
    have hA_sub : Subtype.val '' A ⊆ E₁ := by
      rintro _ ⟨x, ⟨hx1, hxs⟩, rfl⟩
      have hx1' : (x : ℝ) < 1 / 2 := hx1
      refine ⟨bernoulliMap x, hxs, ?_⟩
      rw [coe_bernoulliMap]
      split_ifs
      · linarith
    have hE₁_sub : E₁ ⊆ (Subtype.val '' A) ∪ {(1 / 2 : ℝ)} := by
      rintro u ⟨y, hys, hyu⟩
      have hu0 : 0 ≤ u := by linarith [y.2.1]
      have hu1 : u ≤ 1 / 2 := by linarith [y.2.2]
      by_cases heq : u = 1 / 2
      · exact Or.inr heq
      · have hlt : u < 1 / 2 := lt_of_le_of_ne hu1 heq
        let x : I := ⟨u, ⟨hu0, by linarith⟩⟩
        have hbx : bernoulliMap x = y := by
          apply Subtype.ext
          rw [coe_bernoulliMap]
          split_ifs
          · exact hyu.symm
          · linarith
        have hx_mem : x ∈ bernoulliMap ⁻¹' s := by
          change bernoulliMap x ∈ s
          rwa [hbx]
        exact Or.inl ⟨x, ⟨hlt, hx_mem⟩, rfl⟩
    have hA_vol : volume (Subtype.val '' A) = volume E₁ := by
      refine le_antisymm (measure_mono hA_sub) ?_
      calc volume E₁
          ≤ volume ((Subtype.val '' A) ∪ {(1 / 2 : ℝ)}) := measure_mono hE₁_sub
        _ ≤ volume (Subtype.val '' A) + volume ({(1 / 2 : ℝ)} : Set ℝ) := measure_union_le _ _
        _ = volume (Subtype.val '' A) := by simp
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    have hE₁_vol : volume E₁ = ENNReal.ofReal (2 : ℝ)⁻¹ * volume E := by
      rw [Real.volume_preimage_mul_left htwo, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
    have hB_vol : volume (Subtype.val '' B) = ENNReal.ofReal (2 : ℝ)⁻¹ * volume E := by
      rw [hB_img, Real.volume_preimage_mul_left htwo,
        abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
        (measurePreserving_sub_right (volume : Measure ℝ) 1).measure_preimage
          hE_meas.nullMeasurableSet]
    rw [hA_vol, hE₁_vol, hB_vol, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
    rfl

/-- **Example 6.2**: The Bernoulli marked modal measurable space on $[0, 1]$ equipped with the
graph of $x \mapsto 2x \bmod 1$, the Borel $\sigma$-algebra, and the $\sigma$-ideal of
Lebesgue-null Borel sets. -/
noncomputable def bernoulliMMMSpace : MarkedModalMeasurableSpace :=
  MarkedModalMeasurableSpace.ofMeasurePreserving
    inferInstance volume bernoulliMap measurePreserving_bernoulliMap

/-- The complex measurable $\sigma$-modal algebra $\mathfrak{F}^\dagger$ of `bernoulliMMMSpace`
is nontrivial ($\bot \ne \top$). -/
theorem nontrivial_complexAlgebra_bernoulliMMMSpace :
    Nontrivial bernoulliMMMSpace.ComplexAlgebra := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hrel := Quotient.exact h
  change ((⊥ : bernoulliMMMSpace.space.field) ∆ (⊤ : bernoulliMMMSpace.space.field)) ∈
    bernoulliMMMSpace.nullIdeal.carrier at hrel
  rw [bot_symmDiff] at hrel
  change volume (Set.univ : Set I) = 0 at hrel
  simp at hrel

/-! ### Semantics on `mmm`-spaces and soundness of $\mathsf{MLS}$ (Theorem 6.4) -/

/-- A *marked modal measurable model* (`mmm`-model) $\mathfrak{M} = (\mathfrak{F}, V)$ consists of
an `mmm`-space $\mathfrak{F} = (X, R, \Sigma, N)$ and a measurable valuation
$V : \mathbb{N} \to \Sigma$. -/
structure MarkedModalMeasurableModel where
  /-- Underlying marked modal measurable space $\mathfrak{F}$. -/
  space : MarkedModalMeasurableSpace
  /-- Measurable valuation $V : \mathbb{N} \to \Sigma$. -/
  val : ℕ → space.space.field

/-- Underlying modal measurable model obtained by forgetting the marked ideal $N$. -/
def MarkedModalMeasurableModel.toModalMeasurableModel (M : MarkedModalMeasurableModel) :
    ModalMeasurableModel :=
  ⟨M.space.space, M.val⟩

/-- The quotient interpretation $\llbracket \varphi \rrbracket^{\mathfrak{M}}_N$ of an
$\mathcal{L}_\sigma$-formula in an `mmm`-model $\mathfrak{M} = (\mathfrak{F}, V)$, defined as the
equivalence class of $\llbracket \varphi \rrbracket^{(\mathfrak{F}, V)}$ in
$\mathfrak{F}^\dagger$. -/
noncomputable def markedTruthSet (M : MarkedModalMeasurableModel) (φ : Formula) :
    M.space.ComplexAlgebra :=
  M.space.nullIdeal.toIdeal.mkBooleanQuotient
    ⟨truthSet M.toModalMeasurableModel φ, truthSet_mem M.toModalMeasurableModel φ⟩

/-- Quotient truth sets in an `mmm`-model coincide with algebraic evaluation in the complex
algebra $\mathfrak{F}^\dagger = (\Sigma, \ddiamond)/N$. -/
theorem markedTruthSet_eq_eval (M : MarkedModalMeasurableModel) (φ : Formula) :
    markedTruthSet M φ =
      φ.eval (α := M.space.ComplexAlgebra)
        (fun p ↦ M.space.nullIdeal.toIdeal.mkBooleanQuotient (M.val p)) := by
  have hset :
      (⟨truthSet M.toModalMeasurableModel φ, truthSet_mem M.toModalMeasurableModel φ⟩ :
        M.space.space.field) =
      φ.eval (α := M.space.space.ComplexAlgebra) M.val := by
    apply Subtype.ext
    exact truthSet_eq_coe_eval M.toModalMeasurableModel φ
  rw [markedTruthSet, hset]
  generalize φ = ψ
  induction ψ with
  | var p => rfl
  | neg ψ ih =>
    rw [Formula.eval_neg, Formula.eval_neg, map_compl, ih]
  | bigOr ψ ih =>
    rw [Formula.eval_bigOr, Formula.eval_bigOr]
    change M.space.nullIdeal.toSigmaIdeal.mkSigmaBooleanQuotient
        (SigmaBooleanAlgebra.csup fun n ↦ (ψ n).eval M.val) =
      SigmaBooleanAlgebra.csup fun n ↦ (ψ n).eval
        (fun p ↦ M.space.nullIdeal.toIdeal.mkBooleanQuotient (M.val p))
    rw [map_csup]
    exact SigmaBooleanAlgebra.csup_congr ih
  | diamond ψ ih =>
    rw [Formula.eval_diamond, Formula.eval_diamond, M.space.nullIdeal.mkBooleanQuotient_diamond,
      ih]

/-- Validity of $\varphi$ on an `mmm`-space $\mathfrak{F}$:
$\llbracket \varphi \rrbracket^{(\mathfrak{F}, V)}_N = \top$ for every measurable valuation
$V : \mathbb{N} \to \Sigma$. -/
def MMMValidOn (F : MarkedModalMeasurableSpace) (φ : Formula) : Prop :=
  ∀ V : ℕ → F.space.field, markedTruthSet ⟨F, V⟩ φ = ⊤

/-- Equivalence from Definition 6.3: $\varphi$ is valid on $\mathfrak{F} = (X, R, \Sigma, N)$ if and
only if $X \setminus \llbracket \varphi \rrbracket^{(\mathfrak{F}, V)} \in N$ for every
measurable valuation $V$. -/
theorem mmmValidOn_iff_compl_mem_nullIdeal (F : MarkedModalMeasurableSpace) (φ : Formula) :
    MMMValidOn F φ ↔
      ∀ V : ℕ → F.space.field,
        (⟨(truthSet ⟨F.space, V⟩ φ)ᶜ,
          F.space.field.compl_mem (truthSet_mem ⟨F.space, V⟩ φ)⟩ : F.space.field) ∈
          F.nullIdeal := by
  refine ⟨fun h V ↦ ?_, fun h V ↦ ?_⟩
  · have hrel := Quotient.exact (h V)
    change (⟨truthSet ⟨F.space, V⟩ φ, truthSet_mem ⟨F.space, V⟩ φ⟩ ∆
      (⊤ : F.space.field)) ∈ F.nullIdeal.carrier at hrel
    rw [symmDiff_top] at hrel
    exact hrel
  · apply @Quotient.sound F.space.field F.nullIdeal.toIdeal.symmDiffSetoid
    change (⟨truthSet ⟨F.space, V⟩ φ, truthSet_mem ⟨F.space, V⟩ φ⟩ ∆
      (⊤ : F.space.field)) ∈ F.nullIdeal.carrier
    rw [symmDiff_top]
    exact h V

/-- Validity of a set of axioms $\mathrm{Ax}$ on an `mmm`-space $\mathfrak{F}$. -/
def MMMSetValidOn (F : MarkedModalMeasurableSpace) (Ax : Set Formula) : Prop :=
  ∀ φ ∈ Ax, MMMValidOn F φ

/-- Validity of $\varphi$ across $\mathtt{MMM}(\mathrm{Ax})$, the class of all `mmm`-spaces
validating $\mathrm{Ax}$. -/
def MMMValid (Ax : Set Formula) (φ : Formula) : Prop :=
  ∀ F : MarkedModalMeasurableSpace, MMMSetValidOn F Ax → MMMValidOn F φ

/-- Validity of $\varphi$ on an `mmm`-space $\mathfrak{F}$ coincides with algebraic validity in
its complex measurable $\sigma$-modal algebra $\mathfrak{F}^\dagger$. -/
theorem mmmValidOn_iff_algValid_complexAlgebra (F : MarkedModalMeasurableSpace) (φ : Formula) :
    MMMValidOn F φ ↔ AlgValid F.ComplexAlgebra φ := by
  refine ⟨fun h V ↦ ?_, fun h V ↦ ?_⟩
  · let V₀ : ℕ → F.space.field :=
      fun p ↦ Quotient.out (V p : Quotient F.nullIdeal.toIdeal.symmDiffSetoid)
    have hV₀ : (fun p ↦ F.nullIdeal.toIdeal.mkBooleanQuotient (V₀ p)) = V :=
      funext fun p ↦ Quotient.out_eq (V p : Quotient F.nullIdeal.toIdeal.symmDiffSetoid)
    rw [← hV₀, ← markedTruthSet_eq_eval ⟨F, V₀⟩ φ]
    exact h V₀
  · rw [markedTruthSet_eq_eval ⟨F, V⟩ φ]
    exact h _

/-- **Theorem 6.4 (`thm:mls-sound`)**: For any $\mathrm{Ax} \subseteq \mathcal{L}_\sigma$, the
logic $\mathsf{MLS} \oplus \mathrm{Ax}$ is sound with respect to $\mathtt{MMM}(\mathrm{Ax})$. -/
theorem mls_sound_mmm {Ax : Set Formula} {φ : Formula}
    (h : MLSProvable Ax φ) : MMMValid Ax φ := by
  intro F hAx
  rw [mmmValidOn_iff_algValid_complexAlgebra]
  refine mls_sound h F.ComplexAlgebra fun ψ hψ ↦ ?_
  rw [← mmmValidOn_iff_algValid_complexAlgebra]
  exact hAx ψ hψ

end Papers.arxiv_2606_31862
