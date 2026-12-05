module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Daniel Dobak, Vojtěch Rödl,
   Marcelo Sales, "On Ramsey numbers of Steiner systems", arXiv:2603.06799,
   https://arxiv.org/abs/2603.06799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06799.AuxiliaryBlowup
public import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Bijection-Hypergeometric Bridge and Round 1 Random Exposure

This module formalizes the conditioning/hypergeometric sampling bridge and the Round 1 base-vertex
exposure step of the three-round random exposure proof on the auxiliary $(k, k-1)$-system $R$
(`auxHypergraph`) from Section 3.1 of Ayush Basu, Daniel Dobak, Vojtěch Rödl, and Marcelo Sales,
*"On Ramsey numbers of Steiner systems"* (`arXiv:2603.06799`):

- Conditional hypergeometric sampling formula for uniform bijection extensions (`resEmb`,
  `extBij`, `card_filter_extBij_inter_eq_hypergeometric`) and conditioning bound
  (`card_filter_resEmb_and_le`).
- Contiguous interval partition $[N] = X_I \cup X_\star \cup \bigcup_{i=1}^n X_i$ (`partXI`,
  `partXStar`, `partXBase`) with exact cardinalities and strict block orderings.
- Round 1 exposure of $V_{\mathrm{base}} = \bigcup_{i=1}^n V_i$ (`auxVertBaseAll`,
  `IsRound1Good`, `round1_bad_prob_le`).

## Main declarations

- `Papers.«arxiv-2603.06799».card_filter_extBij_inter_eq_hypergeometric`: hypergeometric law for
  intersection counts under uniform bijection extensions.
- `Papers.«arxiv-2603.06799».card_filter_resEmb_and_le`: law-of-total-probability conditioning
  bound over partial injections.
- `Papers.«arxiv-2603.06799».partXI`, `partXStar`, `partXBase`: contiguous interval partition of
  `Fin (auxN k n)`.
- `Papers.«arxiv-2603.06799».IsRound1Good`, `round1_bad_prob_le`: Round 1 goodness event and its
  exponential upper bound on failure probability.

## Source correspondence

- `ramsey_steiner.tex`, lines 3080–3113: interval partition and Round 1 exposure.
-/

public section

namespace Papers.arxiv_2603_06799

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

/-! ### Uniform bijection extensions and hypergeometric intersection laws -/

section BijectionHypergeometricBridge

private lemma card_equiv_map_eq_const {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (T : Finset α)
    {u₁ u₂ : Finset β}
    (hu₁ : u₁ ∈ (Finset.univ : Finset β).powersetCard #T)
    (hu₂ : u₂ ∈ (Finset.univ : Finset β).powersetCard #T) :
    #(Finset.univ.filter fun σ : α ≃ β ↦ T.map σ.toEmbedding = u₁) =
      #(Finset.univ.filter fun σ : α ≃ β ↦ T.map σ.toEmbedding = u₂) := by
  have hcard : #u₁ = #u₂ := by
    rw [(Finset.mem_powersetCard.mp hu₁).2, (Finset.mem_powersetCard.mp hu₂).2]
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq u₁ u₂ hcard
  refine Finset.card_bij (fun σ _ ↦ σ.trans τ) ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hmap : T.map (σ.trans τ).toEmbedding = (T.map σ.toEmbedding).map τ.toEmbedding := by
      rw [Finset.map_map]
      rfl
    rw [hmap, hσ.2, hτ]
  · intro σ₁ _ σ₂ _ hEq
    ext x
    exact τ.injective (Equiv.congr_fun hEq x)
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    refine ⟨σ.trans τ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hmap : T.map (σ.trans τ.symm).toEmbedding =
          (T.map σ.toEmbedding).map τ.symm.toEmbedding := by
        rw [Finset.map_map]
        rfl
      rw [hmap, hσ.2, ← hτ, Finset.map_map]
      ext y
      simp
    · ext x
      simp

private lemma card_filter_equiv_inter_eq_hypergeometric {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β)
    (T : Finset α) (K : Finset β) (P : Set ℕ) [DecidablePred (· ∈ P)] :
    (#(Finset.univ.filter fun σ : α ≃ β ↦ #(T.map σ.toEmbedding ∩ K) ∈ P) : ℝ) /
        (Fintype.card (α ≃ β) : ℝ) =
      (hypergeometricMeasure (Fintype.card β) #K #T).real P := by
  let σ₀ : α ≃ β := Fintype.equivOfCardEq hcard
  have hNonempty : Nonempty (α ≃ β) := ⟨σ₀⟩
  let U : Finset β := Finset.univ
  let img : (α ≃ β) → Finset β := fun σ ↦ T.map σ.toEmbedding
  have himg_mem : ∀ σ : α ≃ β, img σ ∈ U.powersetCard #T := fun σ ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_map _⟩
  let c : ℕ := #(Finset.univ.filter fun σ : α ≃ β ↦ img σ = img σ₀)
  have hc_pos : 0 < c := Finset.card_pos.mpr ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hfiber : ∀ u ∈ U.powersetCard #T,
      #(Finset.univ.filter fun σ : α ≃ β ↦ img σ = u) = c :=
    fun u hu ↦ card_equiv_map_eq_const T hu (himg_mem σ₀)
  have htotal : Fintype.card (α ≃ β) = (Fintype.card β).choose #T * c := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := img) (s := (Finset.univ : Finset (α ≃ β))) (t := U.powersetCard #T)
      (fun σ _ ↦ himg_mem σ)
    rw [Finset.card_univ] at hsum
    calc
      Fintype.card (α ≃ β) = ∑ u ∈ U.powersetCard #T,
          #(Finset.univ.filter fun σ : α ≃ β ↦ img σ = u) := hsum
      _ = ∑ _u ∈ U.powersetCard #T, c := Finset.sum_congr rfl hfiber
      _ = (Fintype.card β).choose #T * c := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
  have hgood : #(Finset.univ.filter fun σ : α ≃ β ↦ #(img σ ∩ K) ∈ P) =
      #((U.powersetCard #T).filter fun u ↦ #(u ∩ K) ∈ P) * c := by
    have hmaps : ∀ σ ∈ (Finset.univ.filter fun σ : α ≃ β ↦ #(img σ ∩ K) ∈ P),
        img σ ∈ (U.powersetCard #T).filter (fun u ↦ #(u ∩ K) ∈ P) := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨himg_mem σ, hσ.2⟩
    have hsum := Finset.card_eq_sum_card_fiberwise (f := img)
      (s := Finset.univ.filter fun σ : α ≃ β ↦ #(img σ ∩ K) ∈ P)
      (t := (U.powersetCard #T).filter fun u ↦ #(u ∩ K) ∈ P) hmaps
    have hfib2 : ∀ u ∈ (U.powersetCard #T).filter (fun u ↦ #(u ∩ K) ∈ P),
        #((Finset.univ.filter fun σ : α ≃ β ↦ #(img σ ∩ K) ∈ P).filter fun σ ↦ img σ = u) = c := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have heq_set :
          ((Finset.univ.filter fun σ : α ≃ β ↦ #(img σ ∩ K) ∈ P).filter fun σ ↦ img σ = u) =
            (Finset.univ.filter fun σ : α ≃ β ↦ img σ = u) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hu.2, h⟩⟩
      rw [heq_set]
      exact hfiber u hu.1
    calc
      #(Finset.univ.filter fun σ : α ≃ β ↦ #(img σ ∩ K) ∈ P)
          = ∑ u ∈ (U.powersetCard #T).filter (fun u ↦ #(u ∩ K) ∈ P),
              #((Finset.univ.filter fun σ : α ≃ β ↦ #(img σ ∩ K) ∈ P).filter
                fun σ ↦ img σ = u) := hsum
      _ = ∑ _u ∈ (U.powersetCard #T).filter (fun u ↦ #(u ∩ K) ∈ P), c :=
            Finset.sum_congr rfl hfib2
      _ = #((U.powersetCard #T).filter fun u ↦ #(u ∩ K) ∈ P) * c := by
            rw [Finset.sum_const, smul_eq_mul]
  let _ : MeasurableSpace (Finset β) := ⊤
  have _ : MeasurableSingletonClass (Finset β) := ⟨fun _ ↦ trivial⟩
  have hlaw := Finset.map_card_inter_uniformOn_powersetCard U K #T
  have hU_inter : U ∩ K = K := Finset.univ_inter K
  have hU_card : #U = Fintype.card β := Finset.card_univ
  rw [hU_inter, hU_card] at hlaw
  have hmeas : (hypergeometricMeasure (Fintype.card β) #K #T).real P =
      (uniformOn (U.powersetCard #T : Set (Finset β))).real {u : Finset β | #(u ∩ K) ∈ P} := by
    rw [← hlaw, Measure.real,
      Measure.map_apply_of_aemeasurable (Finset.aemeasurable_uniformOn_finset _ _)
        MeasurableSet.of_discrete]
    rfl
  have hset_inter : (U.powersetCard #T : Set (Finset β)) ∩ {u : Finset β | #(u ∩ K) ∈ P} =
      (((U.powersetCard #T).filter fun u ↦ #(u ∩ K) ∈ P) : Set (Finset β)) := by
    ext u
    simp
  rw [hmeas, Measure.real, ← uniformOn_inter_self (U.powersetCard #T).finite_toSet, hset_inter,
    uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hT_le : #T ≤ Fintype.card β := by
    rw [← hcard]
    exact Finset.card_le_univ T
  have hch_pos : (0 : ℝ) < (Fintype.card β).choose #T :=
    Nat.cast_pos.mpr (Nat.choose_pos hT_le)
  have hc_posR : (0 : ℝ) < c := Nat.cast_pos.mpr hc_pos
  rw [Finset.card_powersetCard, hU_card, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, hgood, htotal]
  push_cast
  field_simp

/-- Restriction of a bijection $\psi : V \simeq \mathrm{Fin}\,N$ to a finite subset
$E \subseteq V$. -/
def resEmb {V : Type*} {N : ℕ} (E : Finset V) (ψ : V ≃ Fin N) : ↥E ↪ Fin N :=
  ⟨fun x ↦ ψ x.1, fun _ _ h ↦ Subtype.ext (ψ.injective h)⟩

@[simp]
lemma resEmb_apply {V : Type*} {N : ℕ} (E : Finset V) (ψ : V ≃ Fin N) (x : ↥E) :
    resEmb E ψ x = ψ x.1 := by rfl

/-- The finset of all bijections $\psi : V \simeq \mathrm{Fin}\,N$ extending a fixed partial
injection $f_0 : E \hookrightarrow \mathrm{Fin}\,N$. -/
def extBij {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (E : Finset V) (f₀ : ↥E ↪ Fin N) : Finset (V ≃ Fin N) :=
  Finset.univ.filter fun ψ : V ≃ Fin N ↦ resEmb E ψ = f₀

@[simp]
lemma mem_extBij_iff {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    {E : Finset V} {f₀ : ↥E ↪ Fin N} {ψ : V ≃ Fin N} :
    ψ ∈ extBij E f₀ ↔ resEmb E ψ = f₀ := by
  simp [extBij]

private noncomputable def extBijEquivCompl {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (E : Finset V) (f₀ : ↥E ↪ Fin N) :
    ↥(extBij E f₀) ≃ (↥(Finset.univ \ E) ≃ ↥(Finset.univ \ Finset.univ.map f₀)) where
  toFun ψ :=
    { toFun := fun x ↦ ⟨ψ.1 x.1, by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_map]
        rintro ⟨y, _, hy⟩
        have hres : ψ.1 y.1 = f₀ y := by
          have := (Finset.mem_filter.mp ψ.2).2
          exact congrArg (fun g : ↥E ↪ Fin N ↦ g y) this
        have hxEq : x.1 = y.1 := ψ.1.injective (hy.symm.trans hres.symm)
        exact (Finset.mem_sdiff.mp x.2).2 (hxEq ▸ y.2)⟩
      invFun := fun y ↦ ⟨ψ.1.symm y.1, by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
        have hres : ψ.1 (ψ.1.symm y.1) = f₀ ⟨ψ.1.symm y.1, hmem⟩ := by
          have := (Finset.mem_filter.mp ψ.2).2
          exact congrArg (fun g : ↥E ↪ Fin N ↦ g ⟨ψ.1.symm y.1, hmem⟩) this
        rw [ψ.1.apply_symm_apply] at hres
        exact (Finset.mem_sdiff.mp y.2).2
          (Finset.mem_map.mpr ⟨⟨ψ.1.symm y.1, hmem⟩, Finset.mem_univ _, hres.symm⟩)⟩
      left_inv := fun x ↦ Subtype.ext (ψ.1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ψ.1.apply_symm_apply y.1) }
  invFun σ := ⟨
    { toFun := fun v ↦ if hv : v ∈ E then f₀ ⟨v, hv⟩ else
        (σ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).1
      invFun := fun j ↦
        if hj : j ∈ Finset.univ.map f₀ then
          (Finset.mem_map.mp hj).choose.1
        else
          (σ.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
      left_inv := fun v ↦ by
        by_cases hv : v ∈ E
        · simp only [hv, ↓reduceDIte]
          have hj : f₀ ⟨v, hv⟩ ∈ Finset.univ.map f₀ :=
            Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
          simp only [hj, ↓reduceDIte]
          have hspec := (Finset.mem_map.mp hj).choose_spec.2
          exact congrArg Subtype.val (f₀.injective hspec)
        · simp only [hv, ↓reduceDIte]
          have hcond : ¬ ((σ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).1 ∈
              Finset.univ.map f₀) :=
            (Finset.mem_sdiff.mp (σ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).2).2
          simp only [hcond, ↓reduceDIte]
          exact congrArg Subtype.val
            (σ.symm_apply_apply ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
      right_inv := fun j ↦ by
        by_cases hj : j ∈ Finset.univ.map f₀
        · simp only [hj, ↓reduceDIte]
          have hy_mem : (Finset.mem_map.mp hj).choose.1 ∈ E := (Finset.mem_map.mp hj).choose.2
          simp only [hy_mem, ↓reduceDIte]
          exact (Finset.mem_map.mp hj).choose_spec.2
        · simp only [hj, ↓reduceDIte]
          have hv : ¬ ((σ.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1 ∈ E) :=
            (Finset.mem_sdiff.mp
              (σ.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2).2
          simp only [hv, ↓reduceDIte]
          exact congrArg Subtype.val
            (σ.apply_symm_apply ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩) },
    by
      rw [extBij, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Function.Embedding.ext
      intro x
      change (if hv : x.1 ∈ E then f₀ ⟨x.1, hv⟩ else _) = f₀ x
      simp only [x.2, ↓reduceDIte]⟩
  left_inv ψ := by
    apply Subtype.ext
    apply Equiv.ext
    intro v
    change (if hv : v ∈ E then f₀ ⟨v, hv⟩ else ψ.1 v) = ψ.1 v
    by_cases hv : v ∈ E
    · simp only [hv, ↓reduceDIte]
      have hres := (Finset.mem_filter.mp ψ.2).2
      exact (congrArg (fun g : ↥E ↪ Fin N ↦ g ⟨v, hv⟩) hres).symm
    · simp only [hv, ↓reduceDIte]
  right_inv σ := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change (if hv : x.1 ∈ E then f₀ ⟨x.1, hv⟩ else (σ ⟨x.1, _⟩).1) = (σ x).1
    have hx : ¬ (x.1 ∈ E) := (Finset.mem_sdiff.mp x.2).2
    simp only [hx, ↓reduceDIte, Subtype.eta]

/-- Every partial injection $f_0 : E \hookrightarrow \mathrm{Fin}\,N$ on a type $V$ of cardinality
$N$ admits at least one bijective extension $\psi \in \mathrm{extBij}(E, f_0)$. -/
theorem card_extBij_pos {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (hcard : Fintype.card V = N) (E : Finset V) (f₀ : ↥E ↪ Fin N) :
    0 < #(extBij E f₀) := by
  rw [← Fintype.card_coe, Fintype.card_congr (extBijEquivCompl E f₀)]
  have hEq : Fintype.card ↥(Finset.univ \ E) =
      Fintype.card ↥(Finset.univ \ Finset.univ.map f₀) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff, Finset.card_sdiff,
      Finset.inter_univ, Finset.inter_univ, Finset.card_univ, Finset.card_univ,
      Finset.card_map, Finset.card_univ, Fintype.card_coe, hcard, Fintype.card_fin]
  have _ : Nonempty (↥(Finset.univ \ E) ≃ ↥(Finset.univ \ Finset.univ.map f₀)) :=
    ⟨Fintype.equivOfCardEq hEq⟩
  exact Fintype.card_pos

/-- Conditional hypergeometric sampling formula for uniform bijection extensions: given disjoint
sets $E, S \subseteq V$, an injection $f_0 : E \hookrightarrow \mathrm{Fin}\,N$, and a subset
$K \subseteq \mathrm{Fin}\,N \setminus f_0(E)$, as $\psi : V \simeq \mathrm{Fin}\,N$ ranges
uniformly over `extBij E f₀`, the intersection size $|\psi(S) \cap K|$ follows
`hypergeometricMeasure (N - #E) #K #S`. -/
theorem card_filter_extBij_inter_eq_hypergeometric {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℕ} (hcard : Fintype.card V = N) (E S : Finset V) (hdisj : Disjoint E S)
    (f₀ : ↥E ↪ Fin N) (K : Finset (Fin N)) (hK : K ⊆ Finset.univ \ Finset.univ.map f₀)
    (P : Set ℕ) [DecidablePred (· ∈ P)] :
    (#((extBij E f₀).filter fun ψ ↦ #(S.map ψ.toEmbedding ∩ K) ∈ P) : ℝ) /
        (#(extBij E f₀) : ℝ) =
      (hypergeometricMeasure (N - #E) #K #S).real P := by
  let A := Finset.univ \ E
  let B := Finset.univ \ Finset.univ.map f₀
  have hSA : S ⊆ A := fun v hv ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_right.mp hdisj hv⟩
  let S' : Finset ↥A := S.attach.map ⟨fun v ↦ ⟨v.1, hSA v.2⟩,
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let K' : Finset ↥B := K.attach.map ⟨fun j ↦ ⟨j.1, hK j.2⟩,
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hS'_card : #S' = #S := by rw [Finset.card_map, Finset.card_attach]
  have hK'_card : #K' = #K := by rw [Finset.card_map, Finset.card_attach]
  have hB_card : Fintype.card ↥B = N - #E := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_coe]
  have hAB_card : Fintype.card ↥A = Fintype.card ↥B := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard,
      hB_card]
  let eqv := extBijEquivCompl E f₀
  have hcount_eq : ∀ ψ : ↥(extBij E f₀),
      #(S.map ψ.1.toEmbedding ∩ K) = #(S'.map (eqv ψ).toEmbedding ∩ K') := by
    intro ψ
    refine Finset.card_bij (fun j hj ↦ ⟨j, hK (Finset.mem_inter.mp hj).2⟩) ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_inter.mp hj with ⟨hjS, hjK⟩
      rcases Finset.mem_map.mp hjS with ⟨v, hvS, rfl⟩
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨⟨v, hSA hvS⟩,
          Finset.mem_map.mpr ⟨⟨v, hvS⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
      · exact Finset.mem_map.mpr ⟨⟨ψ.1 v, hjK⟩, Finset.mem_attach _ _, rfl⟩
    · intro _ _ _ _ h
      exact Subtype.mk.inj h
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyS, hyK⟩
      rcases Finset.mem_map.mp hyS with ⟨x, hxS, hxy⟩
      rcases Finset.mem_map.mp hxS with ⟨v, _, rfl⟩
      rcases Finset.mem_map.mp hyK with ⟨w, _, rfl⟩
      have hval : ψ.1 v.1 = w.1 := congrArg Subtype.val hxy
      refine ⟨w.1, Finset.mem_inter.mpr ⟨?_, w.2⟩, rfl⟩
      exact Finset.mem_map.mpr ⟨v.1, v.2, hval⟩
  have hnum : #((extBij E f₀).filter fun ψ ↦ #(S.map ψ.toEmbedding ∩ K) ∈ P) =
      #(Finset.univ.filter fun σ : ↥A ≃ ↥B ↦ #(S'.map σ.toEmbedding ∩ K') ∈ P) := by
    refine Finset.card_bij (fun ψ hψ ↦ eqv ⟨ψ, (Finset.mem_filter.mp hψ).1⟩) ?_ ?_ ?_
    · intro ψ hψ
      rw [Finset.mem_filter] at hψ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hcount_eq ⟨ψ, hψ.1⟩]
      exact hψ.2
    · intro ψ₁ hψ₁ ψ₂ hψ₂ hEq
      exact congrArg Subtype.val (eqv.injective hEq)
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      let ψ := eqv.symm σ
      refine ⟨ψ.1, Finset.mem_filter.mpr ⟨ψ.2, ?_⟩, eqv.apply_symm_apply σ⟩
      rw [hcount_eq ψ, eqv.apply_symm_apply]
      exact hσ.2
  have hden : #(extBij E f₀) = Fintype.card (↥A ≃ ↥B) := by
    rw [← Fintype.card_coe, Fintype.card_congr eqv]
  rw [hnum, hden, ← hB_card, ← hK'_card, ← hS'_card]
  exact card_filter_equiv_inter_eq_hypergeometric hAB_card S' K' P

/-- Law of total probability / conditioning bound over partial injections `f₀ : ↥E ↪ Fin N`: if
every good partial injection `f₀` has at most a `p`-fraction of `Bad` extensions in `extBij E f₀`,
then the total number of bijections satisfying both `Good (resEmb E ψ)` and `Bad ψ` is at most
`p * Fintype.card (V ≃ Fin N)`. -/
theorem card_filter_resEmb_and_le {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (E : Finset V) (Good : (↥E ↪ Fin N) → Prop) [DecidablePred Good]
    (Bad : (V ≃ Fin N) → Prop) [DecidablePred Bad] {p : ℝ} (hp : 0 ≤ p)
    (hcond : ∀ f₀ : ↥E ↪ Fin N, Good f₀ →
      (#((extBij E f₀).filter Bad) : ℝ) ≤ p * (#(extBij E f₀) : ℝ)) :
    (#(Finset.univ.filter fun ψ : V ≃ Fin N ↦ Good (resEmb E ψ) ∧ Bad ψ) : ℝ) ≤
      p * (Fintype.card (V ≃ Fin N) : ℝ) := by
  have hpart1 := Finset.card_eq_sum_card_fiberwise
    (f := resEmb E)
    (s := Finset.univ.filter fun ψ : V ≃ Fin N ↦ Good (resEmb E ψ) ∧ Bad ψ)
    (t := Finset.univ.filter Good)
    (fun ψ hψ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hψ).2.1⟩)
  have hpart2 := Finset.card_eq_sum_card_fiberwise
    (f := resEmb E)
    (s := (Finset.univ : Finset (V ≃ Fin N)))
    (t := (Finset.univ : Finset (↥E ↪ Fin N)))
    (fun ψ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hpart2
  have hfib_eq : ∀ f₀ ∈ Finset.univ.filter Good,
      #((Finset.univ.filter fun ψ : V ≃ Fin N ↦ Good (resEmb E ψ) ∧ Bad ψ).filter
          fun ψ ↦ resEmb E ψ = f₀) =
        #((extBij E f₀).filter Bad) := by
    intro f₀ hf₀
    have hgood := (Finset.mem_filter.mp hf₀).2
    congr 1
    ext ψ
    simp only [extBij, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.symm ▸ hgood, h.2⟩, h.1⟩⟩
  calc
    (#(Finset.univ.filter fun ψ : V ≃ Fin N ↦ Good (resEmb E ψ) ∧ Bad ψ) : ℝ)
        = ∑ f₀ ∈ Finset.univ.filter Good,
            (#((extBij E f₀).filter Bad) : ℝ) := by
          rw [hpart1, Nat.cast_sum]
          exact Finset.sum_congr rfl fun f₀ hf₀ ↦ by rw [hfib_eq f₀ hf₀]
    _ ≤ ∑ f₀ ∈ Finset.univ.filter Good, p * (#(extBij E f₀) : ℝ) :=
          Finset.sum_le_sum fun f₀ hf₀ ↦ hcond f₀ (Finset.mem_filter.mp hf₀).2
    _ ≤ ∑ f₀ ∈ (Finset.univ : Finset (↥E ↪ Fin N)), p * (#(extBij E f₀) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ mul_nonneg hp (Nat.cast_nonneg _)
    _ = p * (Fintype.card (V ≃ Fin N) : ℝ) := by
          rw [← Finset.mul_sum, hpart2, Nat.cast_sum]
          rfl

end BijectionHypergeometricBridge

/-! ### Contiguous interval partition of `Fin (auxN k n)` and Round 1 exposure -/

section ExposurePartitionAndRound1

/-- Local decidable equality on `AuxVertex k n I` derived from finite-domain function equality. -/
local instance instDecidableEqAuxVertex (k n : ℕ) (I : Finset ℕ) :
    DecidableEq (AuxVertex k n I) :=
  @instDecidableEqSum _ _
    (@Sigma.instDecidableEqSigma _ _ inferInstance fun _ ↦ Fintype.decidablePiFintype)
    inferInstance

/-- Target block size $\lfloor N / (4 n^{k-1}) \rfloor$ for the first interval $X_I$. -/
def sizeXI (k n : ℕ) : ℕ := auxN k n / (4 * n ^ (k - 1))

lemma sizeXI_def (k n : ℕ) : sizeXI k n = auxN k n / (4 * n ^ (k - 1)) := by rfl

/-- Target block size $\lfloor N / (4 n^k) \rfloor$ for each base interval $X_i$. -/
def sizeXBase (k n : ℕ) : ℕ := auxN k n / (4 * n ^ k)

lemma sizeXBase_def (k n : ℕ) : sizeXBase k n = auxN k n / (4 * n ^ k) := by rfl

/-- Remaining middle block size $|X_\star| = N - |X_I| - n |X_1|$. -/
def sizeXStar (k n : ℕ) : ℕ := auxN k n - sizeXI k n - n * sizeXBase k n

lemma sizeXStar_def (k n : ℕ) :
    sizeXStar k n = auxN k n - sizeXI k n - n * sizeXBase k n := by rfl

/-- Round 2 base-slice parameter $t = \lfloor n^3 / 8 \rfloor$. -/
def auxT (n : ℕ) : ℕ := n ^ 3 / 8

lemma auxT_def (n : ℕ) : auxT n = n ^ 3 / 8 := by rfl

/-- First interval $X_I \subseteq \mathrm{Fin}\,N$ of the three-round partition. -/
def partXI (k n : ℕ) : Finset (Fin (auxN k n)) :=
  Finset.univ.filter fun x ↦ x.val < sizeXI k n

/-- Middle interval $X_\star \subseteq \mathrm{Fin}\,N$ of the three-round partition. -/
def partXStar (k n : ℕ) : Finset (Fin (auxN k n)) :=
  Finset.univ.filter fun x ↦ sizeXI k n ≤ x.val ∧ x.val < sizeXI k n + sizeXStar k n

/-- Base interval $X_i \subseteq \mathrm{Fin}\,N$ ($1 \le i \le n$) of the three-round partition. -/
def partXBase (k n : ℕ) (i : ↥(Finset.Icc 1 n)) : Finset (Fin (auxN k n)) :=
  Finset.univ.filter fun x ↦
    sizeXI k n + sizeXStar k n + (i.1 - 1) * sizeXBase k n ≤ x.val ∧
      x.val < sizeXI k n + sizeXStar k n + i.1 * sizeXBase k n

private lemma card_fin_filter_Ico {N a b : ℕ} (_hab : a ≤ b) (hb : b ≤ N) :
    #(Finset.univ.filter fun x : Fin N ↦ a ≤ x.val ∧ x.val < b) = b - a := by
  refine (Finset.card_bij (fun (x : Fin N) _ ↦ x.val) ?_ ?_ ?_).trans (Nat.card_Ico a b)
  · intro x hx
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
  · intro x₁ _ x₂ _ h
    exact Fin.ext h
  · intro m hm
    rcases Finset.mem_Ico.mp hm with ⟨hma, hmb⟩
    exact ⟨⟨m, lt_of_lt_of_le hmb hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hma, hmb⟩, rfl⟩

lemma auxM_sq_le_auxN {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    auxM k n ^ 2 ≤ auxN k n := by
  rw [auxN_def]
  have hm1 : 1 ≤ auxM k n := auxM_pos hn
  have hpow : auxM k n ^ 2 ≤ auxM k n ^ (k - 1) :=
    Nat.pow_le_pow_right hm1 (by omega)
  have hmul : auxM k n ^ 2 ≤ auxM k n ^ (k - 1) * ((n - 1).choose (k - 1) + 1) :=
    hpow.trans (Nat.le_mul_of_pos_right _ (by omega))
  omega

lemma mul_sizeXBase_le_sizeXI {k n : ℕ} (hk : 1 ≤ k) :
    n * sizeXBase k n ≤ sizeXI k n := by
  dsimp [sizeXBase, sizeXI]
  have hpow : 4 * n ^ k = (4 * n ^ (k - 1)) * n := by
    have hk1 : k - 1 + 1 = k := by omega
    conv_lhs => rw [← hk1, pow_succ]
    ring
  rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm n]
  exact Nat.div_mul_le_self _ n

lemma sizeXI_add_mul_sizeXBase_le_auxN {k n : ℕ} (hk : 1 ≤ k) :
    sizeXI k n + n * sizeXBase k n ≤ auxN k n / (2 * n ^ (k - 1)) := by
  have h1 : sizeXI k n + n * sizeXBase k n ≤ 2 * sizeXI k n := by
    have := mul_sizeXBase_le_sizeXI (n := n) hk
    omega
  refine h1.trans ?_
  dsimp [sizeXI]
  have hden : 4 * n ^ (k - 1) = (2 * n ^ (k - 1)) * 2 := by ring
  rw [hden, ← Nat.div_div_eq_div_mul, Nat.mul_comm 2]
  exact Nat.div_mul_le_self _ 2

lemma sizeXI_add_sizeXStar_add_mul_le_auxN {k n : ℕ} (hk : 3 ≤ k) :
    sizeXI k n + sizeXStar k n + n * sizeXBase k n = auxN k n := by
  have hle1 : sizeXI k n + n * sizeXBase k n ≤ auxN k n / (2 * n ^ (k - 1)) :=
    sizeXI_add_mul_sizeXBase_le_auxN (by omega)
  have hle2 : auxN k n / (2 * n ^ (k - 1)) ≤ auxN k n := Nat.div_le_self _ _
  dsimp [sizeXStar]
  omega

lemma card_partXI (k n : ℕ) : #(partXI k n) = sizeXI k n := by
  have hle : sizeXI k n ≤ auxN k n := Nat.div_le_self _ _
  have heq : partXI k n =
      Finset.univ.filter (fun x : Fin (auxN k n) ↦ 0 ≤ x.val ∧ x.val < sizeXI k n) := by
    ext x; simp [partXI]
  rw [heq, card_fin_filter_Ico (Nat.zero_le _) hle, Nat.sub_zero]

lemma card_partXStar {k n : ℕ} (hk : 3 ≤ k) :
    #(partXStar k n) = sizeXStar k n := by
  have hsum := sizeXI_add_sizeXStar_add_mul_le_auxN (n := n) hk
  rw [partXStar, card_fin_filter_Ico (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left]

lemma card_partXBase {k n : ℕ} (hk : 3 ≤ k) (i : ↥(Finset.Icc 1 n)) :
    #(partXBase k n i) = sizeXBase k n := by
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp i.2
  have hsum := sizeXI_add_sizeXStar_add_mul_le_auxN (n := n) hk
  have himul : i.1 * sizeXBase k n ≤ n * sizeXBase k n := Nat.mul_le_mul_right _ hin
  have h1mul : (i.1 - 1) * sizeXBase k n + sizeXBase k n = i.1 * sizeXBase k n := by
    simpa [Nat.sub_add_cancel hi1] using (Nat.succ_mul (i.1 - 1) (sizeXBase k n)).symm
  rw [partXBase, card_fin_filter_Ico (by omega) (by omega)]
  omega

lemma partXI_lt_partXStar {k n : ℕ} {x y : Fin (auxN k n)}
    (hx : x ∈ partXI k n) (hy : y ∈ partXStar k n) : x < y := by
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2.1
  exact Fin.lt_def.mpr (lt_of_lt_of_le hx' hy')

lemma partXI_lt_partXBase {k n : ℕ} {i : ↥(Finset.Icc 1 n)} {x y : Fin (auxN k n)}
    (hx : x ∈ partXI k n) (hy : y ∈ partXBase k n i) : x < y := by
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2.1
  exact Fin.lt_def.mpr (lt_of_lt_of_le hx' (by omega))

lemma partXStar_lt_partXBase {k n : ℕ} {i : ↥(Finset.Icc 1 n)} {x y : Fin (auxN k n)}
    (hx : x ∈ partXStar k n) (hy : y ∈ partXBase k n i) : x < y := by
  have hx' := (Finset.mem_filter.mp hx).2.2
  have hy' := (Finset.mem_filter.mp hy).2.1
  exact Fin.lt_def.mpr (lt_of_lt_of_le hx' (by omega))

lemma partXBase_lt_partXBase {k n : ℕ} {i₁ i₂ : ↥(Finset.Icc 1 n)} (hij : i₁.1 < i₂.1)
    {x y : Fin (auxN k n)} (hx : x ∈ partXBase k n i₁) (hy : y ∈ partXBase k n i₂) : x < y := by
  have hx' := (Finset.mem_filter.mp hx).2.2
  have hy' := (Finset.mem_filter.mp hy).2.1
  have hle : i₁.1 * sizeXBase k n ≤ (i₂.1 - 1) * sizeXBase k n :=
    Nat.mul_le_mul_right _ (by omega)
  exact Fin.lt_def.mpr (lt_of_lt_of_le hx' (by omega))

/-- All base vertices $V_{\mathrm{base}} = \bigcup_{i=1}^n V_i \subseteq V(R)$. -/
def auxVertBaseAll (k n : ℕ) (I : Finset ℕ) : Finset (AuxVertex k n I) :=
  (Finset.univ : Finset ↥(Finset.Icc 1 n)).biUnion (auxVertPartBase (k := k) (I := I))

@[simp]
lemma mem_auxVertBaseAll_iff {k n : ℕ} {I : Finset ℕ} {v : AuxVertex k n I} :
    v ∈ auxVertBaseAll k n I ↔
      ∃ (i : ↥(Finset.Icc 1 n)) (c : Fin (auxM k n)), v = Sum.inr (i, c) := by
  simp [auxVertBaseAll]

lemma card_auxVertBaseAll {k n : ℕ} (hn : 1 ≤ n) (I : Finset ℕ) :
    #(auxVertBaseAll k n I) = auxM k n * n := by
  rw [auxVertBaseAll, Finset.card_biUnion]
  · simp only [card_auxVertPartBase, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Nat.card_Icc, smul_eq_mul]
    have hcard : n + 1 - 1 = n := by omega
    rw [hcard, Nat.mul_comm]
  · intro i₁ _ i₂ _ hne
    exact disjoint_auxVertPartBase hne

/-- Round 1 good predicate on the exposed base embedding $f_1 : V_{\mathrm{base}} \hookrightarrow
\mathrm{Fin}\,N$: every base part $V_i$ places at least $t = \lfloor n^3 / 8 \rfloor$ vertices in
its target interval $X_i$. -/
def IsRound1Good {k n : ℕ} {I : Finset ℕ}
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)) : Prop :=
  ∀ i : ↥(Finset.Icc 1 n),
    auxT n ≤ #((Finset.univ.filter fun v : ↥(auxVertBaseAll k n I) ↦
      v.1 ∈ auxVertPartBase (k := k) (I := I) i ∧ f₁ v ∈ partXBase k n i))

lemma isRound1Good_iff {k n : ℕ} {I : Finset ℕ}
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)} :
    IsRound1Good f₁ ↔
      ∀ i : ↥(Finset.Icc 1 n),
        auxT n ≤ #((Finset.univ.filter fun v : ↥(auxVertBaseAll k n I) ↦
          v.1 ∈ auxVertPartBase (k := k) (I := I) i ∧ f₁ v ∈ partXBase k n i)) := Iff.rfl

private lemma card_filter_resEmb_base_eq_inter {k n : ℕ} {I : Finset ℕ}
    (ψ : AuxVertex k n I ≃ Fin (auxN k n)) (i : ↥(Finset.Icc 1 n)) :
    #(Finset.univ.filter fun v : ↥(auxVertBaseAll k n I) ↦
        v.1 ∈ auxVertPartBase (k := k) (I := I) i ∧
          resEmb (auxVertBaseAll k n I) ψ v ∈ partXBase k n i) =
      #((auxVertPartBase (k := k) (I := I) i).map ψ.toEmbedding ∩ partXBase k n i) := by
  have hsub : auxVertPartBase (k := k) (I := I) i ⊆ auxVertBaseAll k n I :=
    Finset.subset_biUnion_of_mem (auxVertPartBase (k := k) (I := I)) (Finset.mem_univ i)
  refine Finset.card_bij (fun (v : ↥(auxVertBaseAll k n I)) _ ↦ ψ v.1) ?_ ?_ ?_
  · intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hvB, hvX⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨v.1, hvB, rfl⟩, hvX⟩
  · intro v₁ _ v₂ _ hEq
    exact Subtype.ext (ψ.injective hEq)
  · intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hyB, hyX⟩
    rcases Finset.mem_map.mp hyB with ⟨u, huB, rfl⟩
    refine ⟨(⟨u, hsub huB⟩ : ↥(auxVertBaseAll k n I)), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB, hyX⟩

private lemma auxN_ge_four_mul_pow_mul_auxM {k n : ℕ} (hk : 3 ≤ k) (hn : 4 ≤ n) :
    4 * n ^ k * auxM k n ≤ auxN k n := by
  have hsq := auxM_sq_le_auxN (n := n) hk (by omega)
  refine le_trans ?_ hsq
  rw [auxM_def]
  have hexp : n ^ k * n ^ (k + 3) = n ^ (2 * k + 3) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : (n ^ (k + 3)) ^ 2 = n ^ 3 * n ^ (2 * k + 3) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [mul_assoc, hexp, hpow2]
  have h4 : 4 ≤ n ^ 3 := by
    calc 4 ≤ 4 ^ 3 := by norm_num
      _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  exact Nat.mul_le_mul_right _ h4

/-- Round 1 failure probability bound: for all $k \ge 3$ and $n \ge 64$, the fraction of bijections
$\psi : V(R) \simeq \mathrm{Fin}\,N$ failing `IsRound1Good` is at most
$n \exp(-(9/512) n^3)$. -/
theorem round1_bad_prob_le {k n : ℕ} {I : Finset ℕ} (hk : 3 ≤ k) (hn : 64 ≤ n)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    [DecidablePred fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
      ¬ IsRound1Good (resEmb (auxVertBaseAll k n I) ψ)] :
    (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
        ¬ IsRound1Good (resEmb (auxVertBaseAll k n I) ψ)) : ℝ) /
      (Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) : ℝ) ≤
      (n : ℝ) * Real.exp (-((9 / 512 : ℝ) * (n : ℝ) ^ 3)) := by
  have hcardV : Fintype.card (AuxVertex k n I) = auxN k n :=
    card_auxVertex (by omega) hI h1
  have hNonempty : Nonempty (AuxVertex k n I ≃ Fin (auxN k n)) :=
    ⟨Fintype.equivFinOfCardEq hcardV⟩
  have hBpos : (0 : ℝ) < Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hunion_sub :
      (Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ IsRound1Good (resEmb (auxVertBaseAll k n I) ψ)) ⊆
        (Finset.univ : Finset ↥(Finset.Icc 1 n)).biUnion fun i ↦
          Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
            #((auxVertPartBase (k := k) (I := I) i).map ψ.toEmbedding ∩ partXBase k n i) <
              auxT n := by
    intro ψ hψ
    rw [Finset.mem_filter] at hψ
    have hnot := hψ.2
    unfold IsRound1Good at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    rw [card_filter_resEmb_base_eq_inter] at hi
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hper_i : ∀ i : ↥(Finset.Icc 1 n),
      (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          #((auxVertPartBase (k := k) (I := I) i).map ψ.toEmbedding ∩ partXBase k n i) <
            auxT n) : ℝ) /
        (Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) : ℝ) ≤
        Real.exp (-((9 / 512 : ℝ) * (n : ℝ) ^ 3)) := by
    intro i
    let fEmpty : ↥(∅ : Finset (AuxVertex k n I)) ↪ Fin (auxN k n) :=
      ⟨fun x ↦ False.elim (Finset.notMem_empty _ x.2),
        fun x ↦ False.elim (Finset.notMem_empty _ x.2)⟩
    have hextUniv : extBij (∅ : Finset (AuxVertex k n I)) fEmpty = Finset.univ := by
      ext ψ
      simp only [extBij, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      apply Function.Embedding.ext
      intro x
      exact False.elim (Finset.notMem_empty _ x.2)
    have hhyp := card_filter_extBij_inter_eq_hypergeometric hcardV ∅
      (auxVertPartBase (k := k) (I := I) i) (Finset.disjoint_empty_left _) fEmpty
      (partXBase k n i) (by intro x _; simp) {j : ℕ | j < auxT n}
    rw [hextUniv, Finset.card_univ, Finset.card_empty, Nat.sub_zero,
      card_partXBase hk i, card_auxVertPartBase] at hhyp
    simp only [Set.mem_ofPred_eq] at hhyp
    rw [hhyp]
    have hK_le : sizeXBase k n ≤ auxN k n := Nat.div_le_self _ _
    have hm_le : auxM k n ≤ auxN k n := by
      rw [auxN_def]
      exact (Nat.le_mul_of_pos_right (auxM k n) (by omega)).trans le_self_add
    have hN_ge : 4 * n ^ k * auxM k n ≤ auxN k n :=
      auxN_ge_four_mul_pow_mul_auxM hk (by omega)
    have hm_pos : 0 < auxM k n := auxM_pos (by omega)
    have hnk_pos : 0 < n ^ k := Nat.pow_pos (by omega)
    have hN_pos : (0 : ℝ) < auxN k n := by
      have : 0 < 4 * n ^ k * auxM k n := Nat.mul_pos (Nat.mul_pos (by omega) hnk_pos) hm_pos
      exact Nat.cast_pos.mpr (lt_of_lt_of_le this hN_ge)
    set μ : ℝ := (auxM k n : ℝ) * (sizeXBase k n : ℝ) / (auxN k n : ℝ)
    have hK_div : auxN k n < 4 * n ^ k * sizeXBase k n + 4 * n ^ k := by
      set d := 4 * n ^ k
      have hd_pos : 0 < d := Nat.mul_pos (by omega) hnk_pos
      change auxN k n < d * (auxN k n / d) + d
      have hmod := Nat.div_add_mod (auxN k n) d
      have hlt := Nat.mod_lt (auxN k n) hd_pos
      omega
    have hμ_lb : (7 / 32 : ℝ) * (n : ℝ) ^ 3 ≤ μ := by
      have h1 : (auxN k n : ℝ) - 4 * (n : ℝ) ^ k <
          4 * (n : ℝ) ^ k * (sizeXBase k n : ℝ) := by
        have hcast : (auxN k n : ℝ) <
            4 * (n : ℝ) ^ k * (sizeXBase k n : ℝ) + 4 * (n : ℝ) ^ k :=
          by exact_mod_cast hK_div
        linarith
      have h2 : 32 * (n : ℝ) ^ k * (auxM k n : ℝ) ≤ (auxN k n : ℝ) := by
        have hsq := auxM_sq_le_auxN (n := n) hk (by omega)
        have h32 : 32 * n ^ k * auxM k n ≤ auxM k n ^ 2 := by
          rw [auxM_def]
          have hp : (n ^ (k + 3)) ^ 2 = (n ^ 3 * n ^ k) * n ^ (k + 3) := by
            rw [← pow_mul, ← pow_add, ← pow_add]
            congr 1; omega
          rw [hp]
          have h32n : 32 ≤ n ^ 3 := by
            calc 32 ≤ 64 ^ 3 := by norm_num
              _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h32n)
        exact_mod_cast h32.trans hsq
      have hmn : (auxM k n : ℝ) = (n : ℝ) ^ k * (n : ℝ) ^ 3 := by
        rw [auxM_def, pow_add]; push_cast; ring
      have hnk_posR : (0 : ℝ) < (n : ℝ) ^ k := by exact_mod_cast hnk_pos
      rw [le_div_iff₀ hN_pos]
      have h78 : (7 / 8 : ℝ) * (auxN k n : ℝ) ≤ 4 * (n : ℝ) ^ k * (sizeXBase k n : ℝ) := by
        have h4 : 4 * (n : ℝ) ^ k ≤ (1 / 8 : ℝ) * (auxN k n : ℝ) := by
          have hm1R : (1 : ℝ) ≤ auxM k n := by exact_mod_cast hm_pos
          nlinarith
        linarith
      have hmul : ((n : ℝ) ^ 3) * ((7 / 8 : ℝ) * (auxN k n : ℝ)) ≤
          ((n : ℝ) ^ 3) * (4 * (n : ℝ) ^ k * (sizeXBase k n : ℝ)) :=
        mul_le_mul_of_nonneg_left h78 (by positivity)
      rw [hmn]
      linarith
    have hμ_ub : μ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ 3 := by
      have hK_ub : 4 * (n : ℝ) ^ k * (sizeXBase k n : ℝ) ≤ (auxN k n : ℝ) := by
        have : (4 * n ^ k) * sizeXBase k n ≤ auxN k n := Nat.mul_div_le _ _
        exact_mod_cast this
      have hmn : (auxM k n : ℝ) = (n : ℝ) ^ k * (n : ℝ) ^ 3 := by
        rw [auxM_def, pow_add]; push_cast; ring
      have hnk_posR : (0 : ℝ) < (n : ℝ) ^ k := by exact_mod_cast hnk_pos
      rw [div_le_iff₀ hN_pos, hmn]
      have hmul : ((n : ℝ) ^ 3) * (4 * (n : ℝ) ^ k * (sizeXBase k n : ℝ)) ≤
          ((n : ℝ) ^ 3) * (auxN k n : ℝ) :=
        mul_le_mul_of_nonneg_left hK_ub (by positivity)
      linarith
    have ht_ub : (auxT n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ 3 := by
      have : 8 * auxT n ≤ n ^ 3 := Nat.mul_div_le (n ^ 3) 8
      have hcast : 8 * (auxT n : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast this
      linarith
    set s : ℝ := μ - (auxT n : ℝ)
    have hn_posR : (0 : ℝ) < n := by positivity
    have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    have hs_lb : (3 / 32 : ℝ) * (n : ℝ) ^ 3 ≤ s := by linarith
    have hs_nn : 0 ≤ s := le_trans (by positivity) hs_lb
    have hs_le_μ : s ≤ μ := sub_le_self _ (Nat.cast_nonneg _)
    have hset_eq : {j : ℕ | j < auxT n} = {j : ℕ | (j : ℝ) < μ - s} := by
      ext j
      simp only [Set.mem_ofPred_eq, s, sub_sub_cancel]
      exact_mod_cast Iff.rfl
    rw [hset_eq]
    refine (thm_chernoff_lower hK_le hm_le hs_nn hs_le_μ).trans (Real.exp_le_exp.mpr ?_)
    change -s ^ 2 / (2 * μ) ≤ -((9 / 512 : ℝ) * (n : ℝ) ^ 3)
    have hμ_pos : 0 < 2 * μ := by linarith
    rw [div_le_iff₀ hμ_pos]
    have hsq : ((3 / 32 : ℝ) * (n : ℝ) ^ 3) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs_lb 2
    nlinarith
  have hcard_le :
      (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ IsRound1Good (resEmb (auxVertBaseAll k n I) ψ)) : ℝ) ≤
        ∑ i : ↥(Finset.Icc 1 n),
          (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
              #((auxVertPartBase (k := k) (I := I) i).map ψ.toEmbedding ∩ partXBase k n i) <
                auxT n) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hunion_sub).trans (Finset.card_biUnion_le)
  rw [div_le_iff₀ hBpos]
  refine hcard_le.trans ?_
  have hcard_Icc : n + 1 - 1 = n := by omega
  calc
    ∑ i : ↥(Finset.Icc 1 n),
        (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
            #((auxVertPartBase (k := k) (I := I) i).map ψ.toEmbedding ∩ partXBase k n i) <
              auxT n) : ℝ)
        ≤ ∑ _i : ↥(Finset.Icc 1 n),
            Real.exp (-((9 / 512 : ℝ) * (n : ℝ) ^ 3)) *
              (Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (div_le_iff₀ hBpos).mp (hper_i i)
    _ = ((n : ℝ) * Real.exp (-((9 / 512 : ℝ) * (n : ℝ) ^ 3))) *
          (Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
            hcard_Icc, nsmul_eq_mul]
          ring
end ExposurePartitionAndRound1

end Papers.arxiv_2603_06799
