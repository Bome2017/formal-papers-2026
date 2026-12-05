module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Harding and Ilya Shapirovsky, "On Modal Logics of Connectedness in Metric Spaces",
arXiv:2606.31880, https://arxiv.org/abs/2606.31880, EPTCS 447 (2026), pp. 484-499,
doi:10.4204/EPTCS.447.27. Original paper copyright (c) 2026 John Harding and Ilya Shapirovsky,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_31880.CanonicalModel
public import Papers.arxiv_2606_31880.MetricLogics
public import Papers.arxiv_2606_31880.Syntax

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Max

/-!
# The Finite Model Property of Logics of Connectedness (`arXiv:2606.31880`)

Formalization of Section 3 of John Harding and Ilya Shapirovsky,
*On Modal Logics of Connectedness in Metric Spaces* (`arXiv:2606.31880`), establishing the finite
model property for $\mathrm{Metr}(\mathrm{A}) + \mathrm{Con}_a$ and
$\mathrm{Metr}(\mathrm{A}, \Diamond) + \mathrm{Con}_a$ when $\mathrm{A}$ is a finite set of
positive real numbers:

1. **Filtrations**: $\Gamma$-equivalence (`gammaEquiv`, `gammaSetoid`), minimal and maximal
   filtered relations (`minFilteredRel`, `maxFilteredRel`), `IsFiltration`, the filtration lemma
   (`filtration_lemma`), Segerberg's transitive filtration lemma
   (`transGen_minFilteredRel_le_maxFilteredRel`), and finiteness of the quotient for finite
   $\Gamma$ (`finite_quotient_of_finite_gamma`).
2. **Metric closure operations on frames**: the $R$-closure of $D$ (`rClosureGrade`, `rClosure`,
   `rClosure_symm`, `rClosure_comp_sub`), the $\mathrm{A}$-closure (`aClosure`,
   `relList_aClosure_le`, `aClosure_validates_triangle`), and the $(\mathrm{A}, \Diamond)$-closure
   (`aDiaClosure`, `aDiaClosure_validSetOnFrame_metrDiaLogic`, together with `aFrameClosure`).
3. **Connectedness under filtration**: preservation of connectedness when passing to filtrations
   through finite formula sets (`frameConnected_of_filtration_con`).
4. **Finite model property**: `fmp_metrDiaLogic_add_con` and `fmp_metrLogic_add_con` (plus
   consistent-formula forms), building on canonical models from `CanonicalModel`.

## Main declarations

- `gammaEquiv`, `gammaSetoid`, `minFilteredRel`, `maxFilteredRel`,
  `minFilteredRel_le_maxFilteredRel`, `IsFiltration`, `filtration_lemma`,
  `transGen_minFilteredRel_le_maxFilteredRel`, `finite_quotient_of_finite_gamma`.
- `rClosureGrade`, `rClosure`, `rClosure_symm`, `rClosure_comp_sub`, `aClosure`,
  `relList_aClosure_le`, `aClosure_validates_triangle`, `aDiaClosure`,
  `aDiaClosure_validSetOnFrame_metrDiaLogic`, `aFrameClosure`,
  `aFrameClosure_validSetOnFrame_metrLogic`.
- `frameConnected_of_filtration_con`.
- `fmp_metrDiaLogic_add_con`, `fmp_metrDiaLogic_add_con_of_consistent`,
  `fmp_metrLogic_add_con`, `fmp_metrLogic_add_con_of_consistent`.

## Source correspondence

- `sections/3-FMP.tex` (lines 1–436):
  - `\label{def:epi}` (`gammaEquiv`, `minFilteredRel`, `maxFilteredRel`,
    `minFilteredRel_le_maxFilteredRel`).
  - `\label{defn: filtration}` (`IsFiltration`), `\label{Lemma:Filtration}` (`filtration_lemma`),
    `\label{lemma:poly:transFiltr}` (`transGen_minFilteredRel_le_maxFilteredRel`).
  - `\label{lem:poly:bcclosure}` (`rClosureGrade`, `rClosure`, `rClosure_symm`,
    `rClosure_comp_sub`).
  - `\label{defn: A-closure}` (`aClosure`), `\label{lem:poly:Pclosure}` (`relList_aClosure_le`,
    `aClosure_validates_triangle`), `\label{lem:poly-twoclosures}` (`aDiaClosure`,
    `aDiaClosure_validSetOnFrame_metrDiaLogic`).
  - `\label{lemma:poly:connFiltr}` (`frameConnected_of_filtration_con`).
  - `\label{thm:poly:fmp-top-manyD}` (`fmp_metrDiaLogic_add_con`, `fmp_metrLogic_add_con`).

## Formalization Notes

None.
-/

@[expose] public section

namespace MetricModalLogic

section ListRelHelpers

private lemma relList_map {ι₁ ι₂ W : Type*} (R : ι₂ → W → W → Prop) (f : ι₁ → ι₂)
    (l : List ι₁) : relList R (l.map f) = relList (fun i ↦ R (f i)) l := by
  induction l with | nil => simp | cons i l ih => simp [relList_cons, ih]

private lemma relList_singleton {ι W : Type*} (R : ι → W → W → Prop) (i : ι) :
    relList R [i] = R i := by funext x y; apply propext; simp [relList_cons, relComp_iff]

private lemma relList_reverse {ι W : Type*} {R : ι → W → W → Prop}
    (hR : ∀ i x y, R i x y → R i y x) (l : List ι) {x y : W} (h : relList R l x y) :
    relList R l.reverse y x := by
  induction l generalizing x y with
  | nil => simp_all
  | cons i l ih =>
    simp only [relList_cons, relComp_iff] at h; obtain ⟨z, hxz, hzy⟩ := h
    rw [List.reverse_cons, relList_append, relComp_iff]
    exact ⟨z, ih hzy, by simpa [relList_singleton] using hR i x z hxz⟩

end ListRelHelpers

section Filtrations

variable {ι P W : Type*}

/-- Equivalence relation $\sim_\Gamma$ on worlds induced by agreeing on all formulas in $\Gamma$. -/
def gammaEquiv (R : ι → W → W → Prop) (V : P → Set W) (Γ : Set (PolyFormula ι P))
    (x y : W) : Prop := ∀ ψ ∈ Γ, Satisfies R V x ψ ↔ Satisfies R V y ψ
lemma gammaEquiv_def (R : ι → W → W → Prop) (V : P → Set W) (Γ : Set (PolyFormula ι P))
    (x y : W) : gammaEquiv R V Γ x y = (∀ ψ ∈ Γ, Satisfies R V x ψ ↔ Satisfies R V y ψ) := rfl
@[simp, grind =] theorem gammaEquiv_iff {R : ι → W → W → Prop} {V : P → Set W}
    {Γ : Set (PolyFormula ι P)} {x y : W} :
    gammaEquiv R V Γ x y ↔ ∀ ψ ∈ Γ, Satisfies R V x ψ ↔ Satisfies R V y ψ := Iff.rfl

/-- `gammaEquiv` is an equivalence relation on worlds. -/
theorem equivalence_gammaEquiv (R : ι → W → W → Prop) (V : P → Set W)
    (Γ : Set (PolyFormula ι P)) : Equivalence (gammaEquiv R V Γ) where
  refl _ _ _ := Iff.rfl
  symm h ψ hψ := (h ψ hψ).symm
  trans h₁ h₂ ψ hψ := (h₁ ψ hψ).trans (h₂ ψ hψ)

/-- Setoid on `W` induced by $\Gamma$-equivalence `gammaEquiv R V Γ`. -/
def gammaSetoid (R : ι → W → W → Prop) (V : P → Set W) (Γ : Set (PolyFormula ι P)) :
    Setoid W := ⟨gammaEquiv R V Γ, equivalence_gammaEquiv R V Γ⟩
lemma gammaSetoid_def (R : ι → W → W → Prop) (V : P → Set W) (Γ : Set (PolyFormula ι P)) :
    gammaSetoid R V Γ = ⟨gammaEquiv R V Γ, equivalence_gammaEquiv R V Γ⟩ := rfl
@[simp] theorem gammaSetoid_r {R : ι → W → W → Prop} {V : P → Set W} {Γ : Set (PolyFormula ι P)}
    {x y : W} : (gammaSetoid R V Γ).r x y ↔ gammaEquiv R V Γ x y := Iff.rfl

lemma minFilteredRel_wd (s : Setoid W) (R : W → W → Prop) {x₁ y₁ x₂ y₂ : W}
    (hx : s.r x₁ x₂) (hy : s.r y₁ y₂) :
    (∃ x' y', s.r x' x₁ ∧ s.r y' y₁ ∧ R x' y') = (∃ x' y', s.r x' x₂ ∧ s.r y' y₂ ∧ R x' y') := by
  apply propext; constructor <;> rintro ⟨x', y', hx', hy', hR⟩
  · exact ⟨x', y', s.trans hx' hx, s.trans hy' hy, hR⟩
  · exact ⟨x', y', s.trans hx' (s.symm hx), s.trans hy' (s.symm hy), hR⟩

/-- Minimal filtered relation $R_\sim$ on `Quotient s` induced by `R : W → W → Prop`. -/
def minFilteredRel (s : Setoid W) (R : W → W → Prop) : Quotient s → Quotient s → Prop :=
  fun a b ↦ Quotient.liftOn₂ a b (fun x y ↦ ∃ x' y', s.r x' x ∧ s.r y' y ∧ R x' y')
    (fun _ _ _ _ hx hy ↦ minFilteredRel_wd s R hx hy)
lemma minFilteredRel_def (s : Setoid W) (R : W → W → Prop) (a b : Quotient s) :
    minFilteredRel s R a b = Quotient.liftOn₂ a b
      (fun x y ↦ ∃ x' y', s.r x' x ∧ s.r y' y ∧ R x' y')
      (fun _ _ _ _ hx hy ↦ minFilteredRel_wd s R hx hy) := rfl
@[simp, grind =] theorem minFilteredRel_mk (s : Setoid W) (R : W → W → Prop) (x y : W) :
    minFilteredRel s R (Quotient.mk s x) (Quotient.mk s y) ↔
      ∃ x' y', s.r x' x ∧ s.r y' y ∧ R x' y' := Iff.rfl
/-- Lifting a pair `R x y` to the minimal filtered relation. -/
theorem minFilteredRel_of_rel {s : Setoid W} {R : W → W → Prop} {x y : W} (h : R x y) :
    minFilteredRel s R (Quotient.mk s x) (Quotient.mk s y) := ⟨x, y, s.refl x, s.refl y, h⟩
/-- The minimal filtered relation preserves reflexivity. -/
theorem minFilteredRel_refl {s : Setoid W} {R : W → W → Prop} (hR : ∀ x, R x x)
    (a : Quotient s) : minFilteredRel s R a a := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a; exact minFilteredRel_of_rel (hR x)
/-- The minimal filtered relation preserves symmetry. -/
theorem minFilteredRel_symm {s : Setoid W} {R : W → W → Prop} (hR : ∀ x y, R x y → R y x)
    {a b : Quotient s} (h : minFilteredRel s R a b) : minFilteredRel s R b a := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a; obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  obtain ⟨x', y', hx', hy', hxy⟩ := h; exact ⟨y', x', hy', hx', hR x' y' hxy⟩

lemma maxFilteredRel_wd (R : ι → W → W → Prop) (V : P → Set W) (Γ : Set (PolyFormula ι P))
    (s : Setoid W) (hs : ∀ x y, s.r x y → gammaEquiv R V Γ x y) (i : ι)
    {x₁ y₁ x₂ y₂ : W} (hx : s.r x₁ x₂) (hy : s.r y₁ y₂) :
    (∀ ψ, PolyFormula.dia i ψ ∈ Γ → ψ ∈ Γ → Satisfies R V y₁ ψ → Satisfies R V x₁ (.dia i ψ)) =
      (∀ ψ, PolyFormula.dia i ψ ∈ Γ → ψ ∈ Γ →
        Satisfies R V y₂ ψ → Satisfies R V x₂ (.dia i ψ)) := by
  apply propext; constructor <;> intro h ψ hdia hψ hy'
  · exact (hs x₁ x₂ hx (.dia i ψ) hdia).mp (h ψ hdia hψ ((hs y₁ y₂ hy ψ hψ).mpr hy'))
  · exact (hs x₁ x₂ hx (.dia i ψ) hdia).mpr (h ψ hdia hψ ((hs y₁ y₂ hy ψ hψ).mp hy'))

/-- Maximal filtered relation $R^\Gamma_{i,\sim}$ on `Quotient s` for a refinement `s` of
`gammaEquiv R V Γ`. -/
def maxFilteredRel (R : ι → W → W → Prop) (V : P → Set W) (Γ : Set (PolyFormula ι P))
    (s : Setoid W) (hs : ∀ x y, s.r x y → gammaEquiv R V Γ x y) (i : ι) :
    Quotient s → Quotient s → Prop :=
  fun a b ↦ Quotient.liftOn₂ a b
    (fun x y ↦ ∀ ψ, PolyFormula.dia i ψ ∈ Γ → ψ ∈ Γ →
      Satisfies R V y ψ → Satisfies R V x (.dia i ψ))
    (fun _ _ _ _ hx hy ↦ maxFilteredRel_wd R V Γ s hs i hx hy)
lemma maxFilteredRel_def (R : ι → W → W → Prop) (V : P → Set W) (Γ : Set (PolyFormula ι P))
    (s : Setoid W) (hs : ∀ x y, s.r x y → gammaEquiv R V Γ x y) (i : ι) (a b : Quotient s) :
    maxFilteredRel R V Γ s hs i a b = Quotient.liftOn₂ a b
      (fun x y ↦ ∀ ψ, PolyFormula.dia i ψ ∈ Γ → ψ ∈ Γ →
        Satisfies R V y ψ → Satisfies R V x (.dia i ψ))
      (fun _ _ _ _ hx hy ↦ maxFilteredRel_wd R V Γ s hs i hx hy) := rfl
@[simp, grind =] theorem maxFilteredRel_mk (R : ι → W → W → Prop) (V : P → Set W)
    (Γ : Set (PolyFormula ι P)) (s : Setoid W) (hs : ∀ x y, s.r x y → gammaEquiv R V Γ x y)
    (i : ι) (x y : W) :
    maxFilteredRel R V Γ s hs i (Quotient.mk s x) (Quotient.mk s y) ↔
      ∀ ψ, PolyFormula.dia i ψ ∈ Γ → ψ ∈ Γ →
        Satisfies R V y ψ → Satisfies R V x (.dia i ψ) := Iff.rfl

/-- Characterization of `maxFilteredRel` on quotient classes when `Γ` is subformula-closed. -/
theorem maxFilteredRel_mk_of_isSubClosed {R : ι → W → W → Prop} {V : P → Set W}
    {Γ : Set (PolyFormula ι P)} (hΓ : IsSubClosed Γ) (s : Setoid W)
    (hs : ∀ x y, s.r x y → gammaEquiv R V Γ x y) (i : ι) (x y : W) :
    maxFilteredRel R V Γ s hs i (Quotient.mk s x) (Quotient.mk s y) ↔
      ∀ ψ, PolyFormula.dia i ψ ∈ Γ → Satisfies R V y ψ → Satisfies R V x (.dia i ψ) :=
  ⟨fun h ψ hdia hy ↦ h ψ hdia (hΓ.dia hdia) hy, fun h ψ hdia _ hy ↦ h ψ hdia hy⟩
/-- Enlarging `Γ` shrinks the maximal filtered relation. -/
theorem maxFilteredRel_mono_gamma {R : ι → W → W → Prop} {V : P → Set W}
    {Γ₁ Γ₂ : Set (PolyFormula ι P)} (hsub : Γ₁ ⊆ Γ₂) {s : Setoid W}
    {hs₁ : ∀ x y, s.r x y → gammaEquiv R V Γ₁ x y}
    {hs₂ : ∀ x y, s.r x y → gammaEquiv R V Γ₂ x y} {i : ι} {a b : Quotient s}
    (h : maxFilteredRel R V Γ₂ s hs₂ i a b) : maxFilteredRel R V Γ₁ s hs₁ i a b := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a; obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  exact fun ψ hdia hψ hy ↦ h ψ (hsub hdia) (hsub hψ) hy
/-- Every minimal filtered relation is contained in the corresponding maximal filtered relation. -/
theorem minFilteredRel_le_maxFilteredRel {R : ι → W → W → Prop} {V : P → Set W}
    {Γ : Set (PolyFormula ι P)} {s : Setoid W}
    (hs : ∀ x y, s.r x y → gammaEquiv R V Γ x y) {i : ι} {a b : Quotient s}
    (h : minFilteredRel s (R i) a b) : maxFilteredRel R V Γ s hs i a b := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a; obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  obtain ⟨x', y', hx', hy', hR⟩ := h; intro ψ hdia hψ hy
  exact (hs x' x hx' (.dia i ψ) hdia).mp ⟨y', hR, (hs y' y hy' ψ hψ).mpr hy⟩

/-- A model `(Quotient s, Rhat, Vhat)` is a filtration of `(W, R, V)` through `Γ`. -/
def IsFiltration (R : ι → W → W → Prop) (V : P → Set W) (Γ : Set (PolyFormula ι P))
    (s : Setoid W) (Rhat : ι → Quotient s → Quotient s → Prop)
    (Vhat : P → Set (Quotient s)) : Prop :=
  ∃ hs : ∀ x y, s.r x y → gammaEquiv R V Γ x y,
    (∀ p : P, PolyFormula.var p ∈ Γ → Vhat p = Quotient.mk s '' V p) ∧
    (∀ i a b, minFilteredRel s (R i) a b → Rhat i a b) ∧
    (∀ i a b, Rhat i a b → maxFilteredRel R V Γ s hs i a b)
lemma isFiltration_def (R : ι → W → W → Prop) (V : P → Set W) (Γ : Set (PolyFormula ι P))
    (s : Setoid W) (Rhat : ι → Quotient s → Quotient s → Prop) (Vhat : P → Set (Quotient s)) :
    IsFiltration R V Γ s Rhat Vhat =
      (∃ hs : ∀ x y, s.r x y → gammaEquiv R V Γ x y,
        (∀ p : P, PolyFormula.var p ∈ Γ → Vhat p = Quotient.mk s '' V p) ∧
        (∀ i a b, minFilteredRel s (R i) a b → Rhat i a b) ∧
        (∀ i a b, Rhat i a b → maxFilteredRel R V Γ s hs i a b)) := rfl
theorem isFiltration_iff {R : ι → W → W → Prop} {V : P → Set W} {Γ : Set (PolyFormula ι P)}
    {s : Setoid W} {Rhat : ι → Quotient s → Quotient s → Prop} {Vhat : P → Set (Quotient s)} :
    IsFiltration R V Γ s Rhat Vhat ↔
      ∃ hs : ∀ x y, s.r x y → gammaEquiv R V Γ x y,
        (∀ p : P, PolyFormula.var p ∈ Γ → Vhat p = Quotient.mk s '' V p) ∧
        (∀ i a b, minFilteredRel s (R i) a b → Rhat i a b) ∧
        (∀ i a b, Rhat i a b → maxFilteredRel R V Γ s hs i a b) := Iff.rfl

/-- A filtration equivalence refines $\Gamma$-equivalence. -/
theorem IsFiltration.refines {R : ι → W → W → Prop} {V : P → Set W} {Γ : Set (PolyFormula ι P)}
    {s : Setoid W} {Rhat : ι → Quotient s → Quotient s → Prop} {Vhat : P → Set (Quotient s)}
    (h : IsFiltration R V Γ s Rhat Vhat) : ∀ x y, s.r x y → gammaEquiv R V Γ x y := h.choose
/-- A filtration preserves truth of variables in $\Gamma$. -/
theorem IsFiltration.mem_vhat_iff {R : ι → W → W → Prop} {V : P → Set W}
    {Γ : Set (PolyFormula ι P)} {s : Setoid W} {Rhat : ι → Quotient s → Quotient s → Prop}
    {Vhat : P → Set (Quotient s)} (h : IsFiltration R V Γ s Rhat Vhat) {p : P}
    (hp : PolyFormula.var p ∈ Γ) (x : W) : Quotient.mk s x ∈ Vhat p ↔ x ∈ V p := by
  obtain ⟨hs, hv, _, _⟩ := h; rw [hv p hp]
  exact ⟨fun ⟨x', hx', hEq⟩ ↦ (hs x' x (Quotient.eq.mp hEq) (.var p) hp).mp hx',
    fun hx ↦ ⟨x, hx, rfl⟩⟩
/-- Every filtration relation contains the minimal filtered relation. -/
theorem IsFiltration.min_le {R : ι → W → W → Prop} {V : P → Set W} {Γ : Set (PolyFormula ι P)}
    {s : Setoid W} {Rhat : ι → Quotient s → Quotient s → Prop} {Vhat : P → Set (Quotient s)}
    (h : IsFiltration R V Γ s Rhat Vhat) : ∀ i a b, minFilteredRel s (R i) a b → Rhat i a b :=
  h.choose_spec.2.1
/-- Every filtration relation is contained in the maximal filtered relation. -/
theorem IsFiltration.le_max {R : ι → W → W → Prop} {V : P → Set W} {Γ : Set (PolyFormula ι P)}
    {s : Setoid W} {Rhat : ι → Quotient s → Quotient s → Prop} {Vhat : P → Set (Quotient s)}
    (h : IsFiltration R V Γ s Rhat Vhat) :
    ∀ i a b, Rhat i a b → maxFilteredRel R V Γ s h.refines i a b := h.choose_spec.2.2

/-- Filtration lemma: satisfaction in a model agrees with satisfaction in any filtration through
a subformula-closed set `Γ` for every formula in `Γ`. -/
theorem filtration_lemma {R : ι → W → W → Prop} {V : P → Set W} {Γ : Set (PolyFormula ι P)}
    (hΓ : IsSubClosed Γ) {s : Setoid W} {Rhat : ι → Quotient s → Quotient s → Prop}
    {Vhat : P → Set (Quotient s)} (hfilt : IsFiltration R V Γ s Rhat Vhat) (x : W)
    {ψ : PolyFormula ι P} (hψ : ψ ∈ Γ) :
    Satisfies R V x ψ ↔ Satisfies Rhat Vhat (Quotient.mk s x) ψ := by
  induction ψ generalizing x with
  | var p => exact (hfilt.mem_vhat_iff hψ x).symm
  | bot => simp
  | imp φ χ ih₁ ih₂ => simp only [satisfies_imp, ih₁ x (hΓ.imp_left hψ), ih₂ x (hΓ.imp_right hψ)]
  | dia i φ ih =>
    have hφ : φ ∈ Γ := hΓ.dia hψ; simp only [satisfies_dia]; constructor
    · rintro ⟨y, hxy, hy⟩
      exact ⟨Quotient.mk s y, hfilt.min_le i _ _ (minFilteredRel_of_rel hxy), (ih y hφ).mp hy⟩
    · rintro ⟨a, hxa, ha⟩; obtain ⟨y, rfl⟩ := Quotient.exists_rep a
      exact hfilt.le_max i _ _ hxa φ hψ hφ ((ih y hφ).mpr ha)

/-- Segerberg's transitive filtration lemma: if $\Diamond_i \Diamond_i \psi \to \Diamond_i \psi$
holds throughout `(W, R, V)`, then the transitive closure of the minimal filtered relation is
contained in the maximal filtered relation. -/
theorem transGen_minFilteredRel_le_maxFilteredRel {R : ι → W → W → Prop} {V : P → Set W}
    {Γ : Set (PolyFormula ι P)} (i : ι)
    (htrans : ∀ ψ, ValidInModel R V ((PolyFormula.dia i (.dia i ψ)).imp (.dia i ψ)))
    {a b : Quotient (gammaSetoid R V Γ)}
    (h : Relation.TransGen (minFilteredRel (gammaSetoid R V Γ) (R i)) a b) :
    maxFilteredRel R V Γ (gammaSetoid R V Γ) (fun _ _ h ↦ h) i a b := by
  induction h using Relation.TransGen.head_induction_on with
  | single hab => exact minFilteredRel_le_maxFilteredRel (fun _ _ h ↦ h) hab
  | @head a c hab _ ih =>
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a; obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b; intro ψ hdia hψ hy
    obtain ⟨x', z', hx', hz', hxz⟩ := hab
    exact (hx' (.dia i ψ) hdia).mp
      (htrans ψ x' ⟨z', hxz, (hz' (.dia i ψ) hdia).mpr (ih ψ hdia hψ hy)⟩)

/-- The quotient of a model by $\Gamma$-equivalence is finite whenever `Γ` is finite. -/
theorem finite_quotient_of_finite_gamma {R : ι → W → W → Prop} {V : P → Set W}
    {Γ : Set (PolyFormula ι P)} (hΓ : Γ.Finite) : Finite (Quotient (gammaSetoid R V Γ)) := by
  classical
  let _ : Finite Γ := hΓ.to_subtype
  let f : Quotient (gammaSetoid R V Γ) → (Γ → Bool) :=
    Quotient.lift (fun x ψ ↦ decide (Satisfies R V x ψ.1)) (fun _ _ hxy ↦ by
      funext ψ; simp [hxy ψ.1 ψ.2])
  refine Finite.of_injective f fun a b hab ↦ ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a; obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  exact Quotient.sound fun ψ hψ ↦ by simpa [f] using congr_fun hab ⟨ψ, hψ⟩

end Filtrations

section MetricClosures

variable {W : Type*}

/-- Recursive $n$-th grade $S^{(n)}$ in the construction of the $R$-closure of $D$. -/
def rClosureGrade (R D : W → W → Prop) : ℕ → W → W → Prop
  | 0, x, y => D x y ∨ D y x
  | n + 1, x, y => relComp (rClosureGrade R D n) R x y ∨ relComp (rClosureGrade R D n) R y x
lemma rClosureGrade_def (R D : W → W → Prop) (n : ℕ) (x y : W) :
    rClosureGrade R D n x y = match n with
      | 0 => D x y ∨ D y x
      | k + 1 => relComp (rClosureGrade R D k) R x y ∨ relComp (rClosureGrade R D k) R y x := by
  cases n <;> rfl
@[simp, grind =] theorem rClosureGrade_zero (R D : W → W → Prop) (x y : W) :
    rClosureGrade R D 0 x y ↔ D x y ∨ D y x := Iff.rfl
@[simp, grind =] theorem rClosureGrade_succ (R D : W → W → Prop) (n : ℕ) (x y : W) :
    rClosureGrade R D (n + 1) x y ↔
      relComp (rClosureGrade R D n) R x y ∨ relComp (rClosureGrade R D n) R y x := Iff.rfl

/-- Every grade `rClosureGrade R D n` is symmetric. -/
theorem rClosureGrade_symm (R D : W → W → Prop) (n : ℕ) {x y : W}
    (h : rClosureGrade R D n x y) : rClosureGrade R D n y x := by
  cases n with | zero => exact h.symm | succ n => exact h.symm

/-- The $R$-closure of $D$, defined as $\bigcup_{n \in \omega} S^{(n)}$. -/
def rClosure (R D : W → W → Prop) (x y : W) : Prop := ∃ n, rClosureGrade R D n x y
lemma rClosure_def (R D : W → W → Prop) (x y : W) :
    rClosure R D x y = ∃ n, rClosureGrade R D n x y := rfl
@[simp, grind =] theorem rClosure_iff {R D : W → W → Prop} {x y : W} :
    rClosure R D x y ↔ ∃ n, rClosureGrade R D n x y := Iff.rfl
/-- `D` is contained in its $R$-closure `rClosure R D`. -/
theorem subset_rClosure {R D : W → W → Prop} {x y : W} (h : D x y) : rClosure R D x y :=
  ⟨0, Or.inl h⟩
/-- The $R$-closure of a reflexive relation is reflexive. -/
theorem rClosure_refl {R D : W → W → Prop} (hD : ∀ x, D x x) (x : W) : rClosure R D x x :=
  subset_rClosure (hD x)
/-- The $R$-closure `rClosure R D` is symmetric. -/
theorem rClosure_symm {R D : W → W → Prop} {x y : W} (h : rClosure R D x y) :
    rClosure R D y x := by obtain ⟨n, hn⟩ := h; exact ⟨n, rClosureGrade_symm R D n hn⟩
/-- The $R$-closure `rClosure R D` satisfies $(rClosure\ R\ D) \circ R \subseteq rClosure\ R\ D$. -/
theorem rClosure_comp_sub {R D : W → W → Prop} {x y : W}
    (h : relComp (rClosure R D) R x y) : rClosure R D x y := by
  obtain ⟨z, ⟨n, hxz⟩, hzy⟩ := h; exact ⟨n + 1, Or.inl ⟨z, hxz, hzy⟩⟩
/-- The $\mathrm{A}$-closure of a parameter-indexed family of relations `(S_r)_{r ∈ A}`. -/
def aClosure (A : Set ℝ) (S : A → W → W → Prop) (r : A) (x y : W) : Prop :=
  ∃ l : List A, (l.map Subtype.val).sum ≤ r.val ∧ relList S l x y
lemma aClosure_def (A : Set ℝ) (S : A → W → W → Prop) (r : A) (x y : W) :
    aClosure A S r x y = ∃ l : List A, (l.map Subtype.val).sum ≤ r.val ∧ relList S l x y := rfl
@[simp, grind =] theorem aClosure_iff {A : Set ℝ} {S : A → W → W → Prop} {r : A} {x y : W} :
    aClosure A S r x y ↔ ∃ l : List A, (l.map Subtype.val).sum ≤ r.val ∧ relList S l x y :=
  Iff.rfl
/-- Each relation `S r` is contained in its $\mathrm{A}$-closure `aClosure A S r`. -/
theorem subset_aClosure {A : Set ℝ} {S : A → W → W → Prop} {r : A} {x y : W} (h : S r x y) :
    aClosure A S r x y := ⟨[r], by simp, by simpa [relList_singleton] using h⟩
/-- The $\mathrm{A}$-closure preserves reflexivity. -/
theorem aClosure_refl {A : Set ℝ} {S : A → W → W → Prop} (hS : ∀ r x, S r x x)
    (r : A) (x : W) : aClosure A S r x x := subset_aClosure (hS r x)
/-- The $\mathrm{A}$-closure preserves symmetry. -/
theorem aClosure_symm {A : Set ℝ} {S : A → W → W → Prop}
    (hS : ∀ r x y, S r x y → S r y x) {r : A} {x y : W} (h : aClosure A S r x y) :
    aClosure A S r y x := by
  obtain ⟨l, hl, hxy⟩ := h
  exact ⟨l.reverse, by simpa [List.map_reverse, List.sum_reverse] using hl,
    relList_reverse hS l hxy⟩

/-- The $\mathrm{A}$-closure satisfies the triangle composition law along any parameter list `l`
whose sum does not exceed `r`. -/
theorem relList_aClosure_le {A : Set ℝ} {S : A → W → W → Prop} {l : List A} {r : A}
    (hl : (l.map Subtype.val).sum ≤ r.val) {x y : W}
    (h : relList (aClosure A S) l x y) : aClosure A S r x y := by
  have haux : ∀ (l : List A) {x y : W}, relList (aClosure A S) l x y →
      ∃ s : List A, (s.map Subtype.val).sum ≤ (l.map Subtype.val).sum ∧ relList S s x y := by
    intro l; induction l with
    | nil => intro x y hnil; simp only [relList_nil] at hnil; exact ⟨[], by simp, by simp [hnil]⟩
    | cons t l ih =>
      intro x y hcons; simp only [relList_cons, relComp_iff] at hcons
      obtain ⟨z, ⟨s₁, hs₁, hxz⟩, hzy⟩ := hcons; obtain ⟨s₂, hs₂, hzy'⟩ := ih hzy
      refine ⟨s₁ ++ s₂, ?_, by rw [relList_append, relComp_iff]; exact ⟨z, hxz, hzy'⟩⟩
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      exact add_le_add hs₁ hs₂
  obtain ⟨s, hs, hxy⟩ := haux l h; exact ⟨s, hs.trans hl, hxy⟩

/-- Any frame whose parameter-indexed relations come from `aClosure A S` validates the triangle
axiom $\Diamond_{\vec{r}} p_0 \to \Diamond_r p_0$. -/
theorem aClosure_validates_triangle_on {ι : Type*} {A : Set ℝ} (S : A → W → W → Prop)
    (f : A → ι) (R : ι → W → W → Prop) (hR : ∀ t, R (f t) = aClosure A S t)
    (l : List A) (r : A) (hl : (l.map Subtype.val).sum ≤ r.val) :
    ValidOnFrame R ((PolyFormula.diaList (l.map f) p0).imp (.dia (f r) p0)) := by
  intro V w; simp only [p0_def, satisfies_imp, satisfies_diaList_iff, satisfies_dia, satisfies_var]
  rintro ⟨v, hv, hv0⟩; rw [relList_map] at hv
  exact ⟨v, hR r ▸ relList_aClosure_le hl (by simpa only [hR] using hv), hv0⟩

/-- The $\mathrm{A}$-closure $(W, (H_r)_{r \in A}, U)$ validates
$\Diamond_{\vec{r}} p_0 \to \Diamond_r p_0$ whenever $\sum \vec{r} \le r$. -/
theorem aClosure_validates_triangle {A : Set ℝ} (S : A → W → W → Prop) (U : W → W → Prop)
    (l : List A) (r : A) (hl : (l.map Subtype.val).sum ≤ r.val) :
    ValidOnFrame (fun i : AMod A ↦ match i with | .univ => U | .dist t => aClosure A S t)
      ((PolyFormula.diaList (l.map AMod.dist) p0).imp (.dia (.dist r) p0)) :=
  aClosure_validates_triangle_on S AMod.dist _ (fun _ ↦ rfl) l r hl

private lemma metrAx_valid_of_aClosure {A : Set ℝ} (S : A → W → W → Prop)
    (hS : ∀ r x y, S r x y → S r y x) (R : AMod A → W → W → Prop)
    (hRuniv : R .univ = fun _ _ ↦ True) (hRdist : ∀ t, R (.dist t) = aClosure A S t) :
    ValidSetOnFrame R (MetrAx A) := by
  intro φ hφ V w; rw [metrAx_def] at hφ
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hφ
  rcases hφ with (rfl | rfl | rfl) | ⟨r, rfl | rfl | ⟨l, hl, rfl⟩⟩
  · simp only [p0_def, satisfies_imp, satisfies_var, satisfies_box, satisfies_dia, hRuniv,
      true_and]; exact fun hw _ _ ↦ ⟨w, hw⟩
  · simp only [p0_def, satisfies_imp, satisfies_var, satisfies_dia, hRuniv, true_and]
    exact fun hw ↦ ⟨w, hw⟩
  · simp only [p0_def, satisfies_imp, satisfies_dia, hRuniv, true_and, satisfies_var]
    rintro ⟨_, v, hv⟩; exact ⟨v, hv⟩
  · simp only [p0_def, satisfies_imp, satisfies_dia, hRuniv, true_and, satisfies_var]
    rintro ⟨v, _, hv⟩; exact ⟨v, hv⟩
  · simp only [p0_def, satisfies_imp, satisfies_var, satisfies_box, satisfies_dia, hRdist]
    exact fun hw v hv ↦ ⟨w, aClosure_symm hS hv, hw⟩
  · exact aClosure_validates_triangle_on S AMod.dist R hRdist l r hl V w

/-- The $(\mathrm{A}, \Diamond)$-closure of a frame `(W, R, (D_r)_{r ∈ A})`. -/
def aDiaClosure (A : Set ℝ) (R : W → W → Prop) (D : A → W → W → Prop) :
    ADiaMod A → W → W → Prop
  | .univ => fun _ _ ↦ True | .closure => Relation.TransGen R
  | .dist r => aClosure A (fun t ↦ rClosure (Relation.TransGen R) (D t)) r
lemma aDiaClosure_def (A : Set ℝ) (R : W → W → Prop) (D : A → W → W → Prop) (i : ADiaMod A) :
    aDiaClosure A R D i = match i with
      | .univ => fun _ _ ↦ True | .closure => Relation.TransGen R
      | .dist r => aClosure A (fun t ↦ rClosure (Relation.TransGen R) (D t)) r := by
  cases i <;> rfl
@[simp, grind =] theorem aDiaClosure_univ (A : Set ℝ) (R : W → W → Prop) (D : A → W → W → Prop) :
    aDiaClosure A R D .univ = fun _ _ ↦ True := rfl
@[simp, grind =] theorem aDiaClosure_closure (A : Set ℝ) (R : W → W → Prop)
    (D : A → W → W → Prop) : aDiaClosure A R D .closure = Relation.TransGen R := rfl
@[simp, grind =] theorem aDiaClosure_dist (A : Set ℝ) (R : W → W → Prop)
    (D : A → W → W → Prop) (r : A) : aDiaClosure A R D (.dist r) =
      aClosure A (fun t ↦ rClosure (Relation.TransGen R) (D t)) r := rfl

private lemma relList_rClosure_comp_sub {A : Set ℝ} {R : W → W → Prop} {D : A → W → W → Prop}
    {l : List A} (hne : l ≠ []) {x z y : W}
    (h1 : relList (fun t ↦ rClosure R (D t)) l x z) (h2 : R z y) :
    relList (fun t ↦ rClosure R (D t)) l x y := by
  induction l generalizing x with
  | nil => exact False.elim (hne rfl)
  | cons t tl ih =>
    cases tl with
    | nil => rw [relList_singleton] at h1 ⊢; exact rClosure_comp_sub ⟨z, h1, h2⟩
    | cons u tl' =>
      simp only [relList_cons, relComp_iff] at h1 ⊢
      obtain ⟨w, hxw, hwz⟩ := h1; exact ⟨w, hxw, ih (List.cons_ne_nil u tl') hwz⟩

/-- For any frame `(W, R, (D_r)_{r ∈ A})` with all relations reflexive, its
$(\mathrm{A}, \Diamond)$-closure validates every axiom of `MetrDiaAx A`. -/
theorem aDiaClosure_validSetOnFrame_metrDiaAx {A : Set ℝ} {R : W → W → Prop}
    {D : A → W → W → Prop} (hR : ∀ x, R x x) (hD : ∀ r x, D r x x) :
    ValidSetOnFrame (aDiaClosure A R D) (MetrDiaAx A) := by
  intro φ hφ; rw [metrDiaAx_def] at hφ
  simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hφ
  rcases hφ with (⟨ψ, hψ, rfl⟩ | (rfl | rfl | rfl)) | ⟨r, rfl⟩
  · intro V w; rw [satisfies_mapMod]
    exact metrAx_valid_of_aClosure (fun t ↦ rClosure (Relation.TransGen R) (D t))
      (fun _ _ _ ↦ rClosure_symm) (fun i ↦ aDiaClosure A R D i.toADiaMod) rfl (fun _ ↦ rfl)
      ψ hψ V w
  · intro V w; simp only [p0_def, satisfies_imp, satisfies_var, satisfies_dia, aDiaClosure_closure]
    exact fun hw ↦ ⟨w, Relation.TransGen.single (hR w), hw⟩
  · intro V w; simp only [p0_def, satisfies_imp, satisfies_dia, aDiaClosure_closure, satisfies_var]
    rintro ⟨u, hwu, v, huv, hv⟩; exact ⟨v, Relation.TransGen.trans hwu huv, hv⟩
  · intro V w; simp only [p0_def, satisfies_imp, satisfies_dia, aDiaClosure_closure,
      aDiaClosure_univ, true_and, satisfies_var]; rintro ⟨v, _, hv⟩; exact ⟨v, hv⟩
  · intro V w; simp only [p0_def, satisfies_imp, satisfies_dia, aDiaClosure_dist,
      aDiaClosure_closure, satisfies_var]
    rintro ⟨z, ⟨l, hl, hxz⟩, v, hzv, hv⟩; by_cases hl0 : l = []
    · subst hl0; simp only [relList_nil] at hxz; subst hxz
      exact ⟨v, subset_aClosure (rClosure_comp_sub ⟨w, rClosure_refl (hD r) w, hzv⟩), hv⟩
    · exact ⟨v, ⟨l, hl, relList_rClosure_comp_sub hl0 hxz hzv⟩, hv⟩

/-- For any frame `(W, R, (D_r)_{r ∈ A})` with all relations reflexive, its
$(\mathrm{A}, \Diamond)$-closure validates `MetrDiaLogic A`. -/
theorem aDiaClosure_validSetOnFrame_metrDiaLogic {A : Set ℝ} {R : W → W → Prop}
    {D : A → W → W → Prop} (hR : ∀ x, R x x) (hD : ∀ r x, D r x x) :
    ValidSetOnFrame (aDiaClosure A R D) (MetrDiaLogic A) :=
  fun _ hφ ↦ soundness_of_validOnFrame (aDiaClosure_validSetOnFrame_metrDiaAx hR hD) hφ

/-- The $\mathrm{A}$-closure of an `AMod A`-frame `(W, (D_r)_{r ∈ A})` endowed with the universal
relation. -/
def aFrameClosure (A : Set ℝ) (D : A → W → W → Prop) : AMod A → W → W → Prop
  | .univ => fun _ _ ↦ True | .dist r => aClosure A (fun t x y ↦ D t x y ∨ D t y x) r
lemma aFrameClosure_def (A : Set ℝ) (D : A → W → W → Prop) (i : AMod A) :
    aFrameClosure A D i = match i with
      | .univ => fun _ _ ↦ True
      | .dist r => aClosure A (fun t x y ↦ D t x y ∨ D t y x) r := by cases i <;> rfl
@[simp, grind =] theorem aFrameClosure_univ (A : Set ℝ) (D : A → W → W → Prop) :
    aFrameClosure A D .univ = fun _ _ ↦ True := rfl
@[simp, grind =] theorem aFrameClosure_dist (A : Set ℝ) (D : A → W → W → Prop) (r : A) :
    aFrameClosure A D (.dist r) = aClosure A (fun t x y ↦ D t x y ∨ D t y x) r := rfl

/-- The $\mathrm{A}$-closure `aFrameClosure A D` validates every axiom of `MetrAx A`. -/
theorem aFrameClosure_validSetOnFrame_metrAx {A : Set ℝ} (D : A → W → W → Prop) :
    ValidSetOnFrame (aFrameClosure A D) (MetrAx A) :=
  metrAx_valid_of_aClosure (fun t x y ↦ D t x y ∨ D t y x) (fun _ _ _ h ↦ h.symm)
    (aFrameClosure A D) rfl (fun _ ↦ rfl)

/-- The $\mathrm{A}$-closure `aFrameClosure A D` validates `MetrLogic A`. -/
theorem aFrameClosure_validSetOnFrame_metrLogic {A : Set ℝ} (D : A → W → W → Prop) :
    ValidSetOnFrame (aFrameClosure A D) (MetrLogic A) :=
  fun _ hφ ↦ soundness_of_validOnFrame (aFrameClosure_validSetOnFrame_metrAx D) hφ

end MetricClosures

section ConnectednessFiltration

private def disjList {ι P : Type*} : List (PolyFormula ι P) → PolyFormula ι P
  | [] => .bot | φ :: l => φ.or (disjList l)

private lemma satisfies_disjList {ι P W : Type*} {R : ι → W → W → Prop} {V : P → Set W} {w : W}
    (l : List (PolyFormula ι P)) :
    Satisfies R V w (disjList l) ↔ ∃ φ ∈ l, Satisfies R V w φ := by
  induction l with | nil => simp [disjList] | cons φ l ih => simp [disjList, ih]

private noncomputable def classFormula {ι P W : Type*} (R : ι → W → W → Prop) (V : P → Set W)
    (w : W) : List (PolyFormula ι P) → PolyFormula ι P
  | [] => .top
  | ψ :: l =>
    let lit : PolyFormula ι P := by classical exact if Satisfies R V w ψ then ψ else ψ.neg
    lit.and (classFormula R V w l)

private lemma satisfies_classFormula {ι P W : Type*} (R : ι → W → W → Prop) (V : P → Set W)
    (w x : W) (l : List (PolyFormula ι P)) :
    Satisfies R V x (classFormula R V w l) ↔
      ∀ ψ ∈ l, Satisfies R V x ψ ↔ Satisfies R V w ψ := by
  classical
  induction l with
  | nil => simp [classFormula]
  | cons ψ l ih =>
    simp only [classFormula, satisfies_and, ih, List.mem_cons, forall_eq_or_imp]
    by_cases hw : Satisfies R V w ψ <;> simp [hw]

/-- Connectedness preservation under filtration: if `(W, R, V)` is a model of a normal logic `L`
interpreting `u` universally and containing `conTop u a` or `conSymm u a`, `Δ` is finite, and
`Rhat` on `Quotient (gammaSetoid R V Δ)` contains the minimal filtered relation of `R a`, then
`Rhat` is graph-connected. -/
theorem frameConnected_of_filtration_con {ι W : Type*}
    {R : ι → W → W → Prop} (V : ℕ → Set W) {Δ : Set (PolyFormula ι ℕ)}
    (hΔfin : Δ.Finite) {u a : ι} (hu : R u = fun _ _ ↦ True)
    {Rhat : Quotient (gammaSetoid R V Δ) → Quotient (gammaSetoid R V Δ) → Prop}
    (hmin : ∀ x y, minFilteredRel (gammaSetoid R V Δ) (R a) x y → Rhat x y)
    {L : Set (PolyFormula ι ℕ)} (hL : IsNormalLogic L)
    (hLvalid : ∀ ψ ∈ L, ValidInModel R V ψ)
    (hcon : conTop u a ∈ L ∨ conSymm u a ∈ L) : FrameConnected Rhat := by
  classical
  let s : Setoid W := gammaSetoid R V Δ
  let _ : Finite (Quotient s) := finite_quotient_of_finite_gamma hΔfin
  intro a₀ b₀
  let Yhat : Set (Quotient s) := {b | Relation.ReflTransGen (fun p q ↦ Rhat p q ∨ Rhat q p) a₀ b}
  by_contra hb₀; have ha₀ : a₀ ∈ Yhat := Relation.ReflTransGen.refl
  have hYhat_fin : Yhat.Finite := Set.toFinite Yhat
  let lΔ := hΔfin.toFinset.toList
  let reps : List W := hYhat_fin.toFinset.toList.map Quotient.out
  let γ : PolyFormula ι ℕ := disjList (reps.map (fun w ↦ classFormula R V w lΔ))
  have hγ_iff : ∀ x : W, Satisfies R V x γ ↔ Quotient.mk s x ∈ Yhat := by
    intro x; simp only [γ, satisfies_disjList, List.mem_map]; constructor
    · rintro ⟨φ, ⟨w, hw, rfl⟩, hx⟩; rw [satisfies_classFormula] at hx
      have hmk : Quotient.mk s x = Quotient.mk s w := Quotient.sound fun ψ hψ ↦
        hx ψ (Finset.mem_toList.mpr (hΔfin.mem_toFinset.mpr hψ))
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
      simpa [hmk, Quotient.out_eq] using hYhat_fin.mem_toFinset.mp (Finset.mem_toList.mp hq)
    · intro hxY
      refine ⟨classFormula R V (Quotient.out (Quotient.mk s x)) lΔ,
        ⟨Quotient.out (Quotient.mk s x), List.mem_map.mpr ⟨Quotient.mk s x,
          Finset.mem_toList.mpr (hYhat_fin.mem_toFinset.mpr hxY), rfl⟩, rfl⟩, ?_⟩
      rw [satisfies_classFormula]; intro ψ hψ
      have hmk : s.r x (Quotient.out (Quotient.mk s x)) := by
        rw [← Quotient.eq]; exact (Quotient.out_eq (Quotient.mk s x)).symm
      exact hmk ψ (hΔfin.mem_toFinset.mp (Finset.mem_toList.mp hψ))
  let x₀ := a₀.out; let z₀ := b₀.out
  have hx₀ : Satisfies R V x₀ γ := (hγ_iff x₀).mpr (by simpa [x₀, Quotient.out_eq] using ha₀)
  have hz₀ : ¬ Satisfies R V z₀ γ := fun h ↦ by
    have hzY : Quotient.mk s z₀ ∈ Yhat := (hγ_iff z₀).mp h
    rw [show Quotient.mk s z₀ = b₀ from Quotient.out_eq b₀] at hzY; exact hb₀ hzY
  rcases hcon with hconTop | hconSymm
  · have hvalid := hLvalid ((conTop u a).subst (fun _ ↦ γ))
      (hL.2.2.2.2.1 _ (fun _ ↦ γ) hconTop) x₀
    simp only [conTop_def, p0_def, PolyFormula.subst_imp, PolyFormula.subst_and,
      PolyFormula.subst_dia, PolyFormula.subst_neg, PolyFormula.subst_var, satisfies_imp,
      satisfies_and, satisfies_dia, satisfies_neg, hu, true_and] at hvalid
    obtain ⟨x₁, ⟨x₂, hx₁₂, hx₂⟩, ⟨x₃, hx₁₃, hx₃⟩⟩ := hvalid ⟨⟨x₀, hx₀⟩, ⟨z₀, hz₀⟩⟩
    by_cases hx₁Y : Quotient.mk s x₁ ∈ Yhat
    · exact hx₃ ((hγ_iff x₃).mpr
        (Relation.ReflTransGen.tail hx₁Y (Or.inl (hmin _ _ (minFilteredRel_of_rel hx₁₃)))))
    · exact hx₁Y (Relation.ReflTransGen.tail ((hγ_iff x₂).mp hx₂)
        (Or.inr (hmin _ _ (minFilteredRel_of_rel hx₁₂))))
  · have hvalid := hLvalid ((conSymm u a).subst (fun _ ↦ γ))
      (hL.2.2.2.2.1 _ (fun _ ↦ γ) hconSymm) x₀
    simp only [conSymm_def, p0_def, PolyFormula.subst_imp, PolyFormula.subst_and,
      PolyFormula.subst_dia, PolyFormula.subst_neg, PolyFormula.subst_var, satisfies_imp,
      satisfies_and, satisfies_dia, satisfies_neg, hu, true_and] at hvalid
    obtain ⟨x₁, hx₁, x₂, hx₁₂, hx₂⟩ := hvalid ⟨⟨x₀, hx₀⟩, ⟨z₀, hz₀⟩⟩
    exact hx₂ ((hγ_iff x₂).mpr (Relation.ReflTransGen.tail ((hγ_iff x₁).mp hx₁)
      (Or.inl (hmin _ _ (minFilteredRel_of_rel hx₁₂)))))

end ConnectednessFiltration

section FiniteModelProperty

/-- `NormalLogicGen (NormalLogicGen Ax ∪ S)` coincides with `NormalLogicGen (Ax ∪ S)`. -/
theorem normalLogicGen_union_eq {ι P : Type*} (Ax S : Set (PolyFormula ι P)) :
    NormalLogicGen (NormalLogicGen Ax ∪ S) = NormalLogicGen (Ax ∪ S) :=
  Set.Subset.antisymm (normalLogicGen_minimal (isNormalLogic_normalLogicGen (Ax ∪ S))
      (Set.union_subset (normalLogicGen_mono Set.subset_union_left)
        (Set.subset_union_right.trans (subset_normalLogicGen (Ax ∪ S)))))
    (normalLogicGen_mono (Set.union_subset_union_left S (subset_normalLogicGen Ax)))

/-- Consistency of `φ` over `Ax ∪ {ψ}` is equivalent to `φ.neg ∉ logicAdd (NormalLogicGen Ax) ψ`. -/
theorem consistent_iff_neg_not_mem_logicAdd {ι P : Type*} (Ax : Set (PolyFormula ι P))
    (ψ φ : PolyFormula ι P) : Consistent (Ax ∪ {ψ}) φ ↔ φ.neg ∉ logicAdd (NormalLogicGen Ax) ψ := by
  rw [consistent_iff, logicAdd_def, normalLogicGen_union_eq, mem_normalLogicGen_iff]

private lemma finite_list_length_le {α : Type*} (hα : Finite α) (n : ℕ) :
    {l : List α | l.length ≤ n}.Finite := by
  induction n with
  | zero =>
    have heq : {l : List α | l.length ≤ 0} = {[]} := by ext l; simp [List.length_eq_zero_iff]
    rw [heq]; exact Set.finite_singleton []
  | succ n ih =>
    have hsub : {l : List α | l.length ≤ n + 1} ⊆
        insert [] ((Set.univ ×ˢ {l : List α | l.length ≤ n}).image (fun p ↦ p.1 :: p.2)) := by
      intro l hl; cases l with
      | nil => exact Set.mem_insert _ _
      | cons a tl =>
        exact Set.mem_insert_of_mem _ ⟨(a, tl), ⟨Set.mem_univ a, by simpa using hl⟩, rfl⟩
    exact ((Set.finite_univ.prod ih).image _).insert [] |>.subset hsub

private def boundedSumLists (A : Set ℝ) : Set (List A) :=
  {l : List A | l = [] ∨ ∃ r : A, (l.map Subtype.val).sum ≤ r.val}

private lemma tail_mem_boundedSumLists {A : Set ℝ} (hApos : ∀ r ∈ A, 0 < r)
    {t : A} {tl : List A} (h : t :: tl ∈ boundedSumLists A) : tl ∈ boundedSumLists A := by
  rcases h with hnil | ⟨r, hr⟩
  · cases hnil
  · refine Or.inr ⟨r, ?_⟩; simp only [List.map_cons, List.sum_cons] at hr; linarith [hApos t.1 t.2]

private lemma finite_boundedSumLists {A : Set ℝ} (hAfin : A.Finite) (hApos : ∀ r ∈ A, 0 < r) :
    (boundedSumLists A).Finite := by
  classical
  have hFinA : Finite A := hAfin.to_subtype
  by_cases hAne : A.Nonempty
  · let F : Finset ℝ := hAfin.toFinset; have hFne := hAfin.toFinset_nonempty.mpr hAne
    let m := F.min' hFne; let M := F.max' hFne
    have hm_pos : 0 < m := hApos m (hAfin.mem_toFinset.mp (F.min'_mem hFne))
    have hm_le : ∀ r : A, m ≤ r.val := fun r ↦ F.min'_le r.1 (hAfin.mem_toFinset.mpr r.2)
    have hle_M : ∀ r : A, r.val ≤ M := fun r ↦ F.le_max' r.1 (hAfin.mem_toFinset.mpr r.2)
    obtain ⟨N, hN⟩ := exists_nat_gt (M / m)
    have hsub : boundedSumLists A ⊆ {l : List A | l.length ≤ N} := by
      intro l hl; rcases hl with rfl | ⟨r, hr⟩
      · simp
      · have hlen_mul : (l.length : ℝ) * m ≤ (l.map Subtype.val).sum := by
          clear hr r; induction l with
          | nil => simp
          | cons t tl ih =>
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons,
              add_mul, one_mul]; linarith [ih, hm_le t]
        exact Nat.le_of_lt (Nat.cast_lt.mp
          (((le_div_iff₀ hm_pos).mpr (hlen_mul.trans (hr.trans (hle_M r)))).trans_lt hN))
    exact (finite_list_length_le hFinA N).subset hsub
  · have hsub : boundedSumLists A ⊆ {[]} := by
      intro l hl; rcases hl with rfl | ⟨r, _⟩
      · rfl
      · exact False.elim (hAne ⟨r.1, r.2⟩)
    exact (Set.finite_singleton []).subset hsub

private lemma isSubClosed_diaList_base {ι : Type*} {A : Set ℝ} (hApos : ∀ r ∈ A, 0 < r)
    (f : A → ι) {Γ : Set (PolyFormula ι ℕ)} (hΓ : IsSubClosed Γ) :
    IsSubClosed {ψ | ∃ l ∈ boundedSumLists A, ∃ χ ∈ Γ, ψ = PolyFormula.diaList (l.map f) χ} := by
  intro ψ hψ η hη; rcases hψ with ⟨l, hl, χ, hχ, rfl⟩; induction l with
  | nil =>
    simp only [List.map_nil, PolyFormula.diaList_nil] at hη
    exact ⟨[], Or.inl rfl, η, hΓ hχ hη, by simp⟩
  | cons t tl ih =>
    simp only [List.map_cons, PolyFormula.diaList_cons, PolyFormula.subformulaSet_dia,
      Set.mem_insert_iff] at hη
    rcases hη with rfl | hη
    · exact ⟨t :: tl, hl, χ, hχ, rfl⟩
    · exact ih (tail_mem_boundedSumLists hApos hl) hη

private lemma isSubClosed_diaList_set {A : Set ℝ} (hApos : ∀ r ∈ A, 0 < r)
    {Γ : Set (PolyFormula (ADiaMod A) ℕ)} (hΓ : IsSubClosed Γ) :
    IsSubClosed {ψ | ∃ l ∈ boundedSumLists A, ∃ χ ∈ Γ,
      ψ = PolyFormula.diaList (l.map ADiaMod.dist) χ ∨
      ψ = .dia .closure (PolyFormula.diaList (l.map ADiaMod.dist) χ)} := by
  have hbase := isSubClosed_diaList_base hApos ADiaMod.dist hΓ
  have hto : ∀ {ψ}, (∃ l ∈ boundedSumLists A, ∃ χ ∈ Γ,
      ψ = PolyFormula.diaList (l.map ADiaMod.dist) χ) →
      ψ ∈ {ψ | ∃ l ∈ boundedSumLists A, ∃ χ ∈ Γ,
        ψ = PolyFormula.diaList (l.map ADiaMod.dist) χ ∨
        ψ = .dia .closure (PolyFormula.diaList (l.map ADiaMod.dist) χ)} :=
    fun ⟨l, hl, χ, hχ, hEq⟩ ↦ ⟨l, hl, χ, hχ, Or.inl hEq⟩
  intro ψ hψ η hη; rcases hψ with ⟨l, hl, χ, hχ, rfl | rfl⟩
  · exact hto (hbase ⟨l, hl, χ, hχ, rfl⟩ hη)
  · simp only [PolyFormula.subformulaSet_dia, Set.mem_insert_iff] at hη
    rcases hη with rfl | hη
    · exact ⟨l, hl, χ, hχ, Or.inr rfl⟩
    · exact hto (hbase ⟨l, hl, χ, hχ, rfl⟩ hη)

private lemma validSetOnFrame_logicAdd_of {ι W : Type*} {F : ι → W → W → Prop}
    {Ax : Set (PolyFormula ι ℕ)} {c : PolyFormula ι ℕ}
    (hAx : ValidSetOnFrame F Ax) (hc : ValidOnFrame F c) :
    ValidSetOnFrame F (NormalLogicGen (Ax ∪ {c})) := fun _ hψ ↦
  soundness_of_validOnFrame (Ax := Ax ∪ {c}) (fun χ hχ ↦ hχ.elim (hAx χ) (fun h ↦ by
    rw [Set.mem_singleton_iff.mp h]; exact hc)) (mem_normalLogicGen_iff.mp hψ)

private lemma fmp_dia_closure_up {A : Set ℝ} {X : Type} {R : ADiaMod A → X → X → Prop}
    {v : ℕ → Set X} {Δ : Set (PolyFormula (ADiaMod A) ℕ)}
    (hDr_symm : ∀ (r : A) (x y : X), R (.dist r) x y → R (.dist r) y x)
    (hDr_cl : ∀ (r : A) (x y z : X), R (.dist r) x y → R .closure y z → R (.dist r) x z)
    {r : A} {x y : X} {ψ : PolyFormula (ADiaMod A) ℕ}
    (hxy : Relation.TransGen (minFilteredRel (gammaSetoid R v Δ) (R .closure))
      (Quotient.mk (gammaSetoid R v Δ) x) (Quotient.mk (gammaSetoid R v Δ) y))
    (hdia : PolyFormula.dia (.dist r) ψ ∈ Δ) (hx : Satisfies R v x (.dia (.dist r) ψ)) :
    Satisfies R v y (.dia (.dist r) ψ) := by
  let s := gammaSetoid R v Δ
  have hstep : ∀ {a b : X}, minFilteredRel s (R .closure) (Quotient.mk s a) (Quotient.mk s b) →
      Satisfies R v a (.dia (.dist r) ψ) → Satisfies R v b (.dia (.dist r) ψ) := by
    rintro a b ⟨a', b', ha', hb', hab'⟩ ha
    obtain ⟨u, ha'u, hu⟩ := (ha' _ hdia).mpr ha
    exact (hb' _ hdia).mp ⟨u, hDr_symm r u b' (hDr_cl r u a' b' (hDr_symm r a' u ha'u) hab'), hu⟩
  have hind : ∀ {p q : Quotient s}, Relation.TransGen (minFilteredRel s (R .closure)) p q →
      ∀ a b : X, p = Quotient.mk s a → q = Quotient.mk s b →
        Satisfies R v a (.dia (.dist r) ψ) → Satisfies R v b (.dia (.dist r) ψ) := by
    intro p q hpq; induction hpq using Relation.TransGen.head_induction_on with
    | single hpq => intro a b ha hb h; subst ha; subst hb; exact hstep hpq h
    | @head p w hpw _ ih =>
      intro a b ha hb h; obtain ⟨z, rfl⟩ := Quotient.exists_rep w; subst ha; subst hb
      exact ih z b rfl rfl (hstep hpw h)
  exact hind hxy x y rfl rfl hx

private lemma fmp_dia_rClosure_grade_max {A : Set ℝ} (hApos : ∀ r ∈ A, 0 < r)
    {X : Type} {R : ADiaMod A → X → X → Prop} {v : ℕ → Set X}
    {Γ Δ : Set (PolyFormula (ADiaMod A) ℕ)} (hΓsub : IsSubClosed Γ) (hΔsub : IsSubClosed Δ)
    (hΔ_eq : Δ = {ψ | ∃ l ∈ boundedSumLists A, ∃ χ ∈ Γ,
      ψ = PolyFormula.diaList (l.map ADiaMod.dist) χ ∨
      ψ = .dia .closure (PolyFormula.diaList (l.map ADiaMod.dist) χ)})
    (hDr_symm : ∀ (r : A) (x y : X), R (.dist r) x y → R (.dist r) y x)
    (hDr_cl : ∀ (r : A) (x y z : X), R (.dist r) x y → R .closure y z → R (.dist r) x z)
    (hcl_trans : ∀ ψ, ValidInModel R v ((PolyFormula.dia .closure (.dia .closure ψ)).imp
      (.dia .closure ψ)))
    (hdist_cl : ∀ (r : A) ψ, ValidInModel R v ((PolyFormula.dia (.dist r) (.dia .closure ψ)).imp
      (.dia (.dist r) ψ)))
    (r : A) (n : ℕ) {x y : X} {ψ : PolyFormula (ADiaMod A) ℕ}
    (hn : rClosureGrade (Relation.TransGen (minFilteredRel (gammaSetoid R v Δ) (R .closure)))
      (minFilteredRel (gammaSetoid R v Δ) (R (.dist r))) n
      (Quotient.mk (gammaSetoid R v Δ) x) (Quotient.mk (gammaSetoid R v Δ) y))
    (hdia : PolyFormula.dia (.dist r) ψ ∈ Δ) (hy : Satisfies R v y (.dia .closure ψ)) :
    Satisfies R v x (.dia (.dist r) ψ) := by
  let s := gammaSetoid R v Δ; let preceq := Relation.TransGen (minFilteredRel s (R .closure))
  have hcl_max : ∀ p q, preceq p q → maxFilteredRel R v Δ s (fun _ _ h ↦ h) .closure p q :=
    fun _ _ h ↦ transGen_minFilteredRel_le_maxFilteredRel ADiaMod.closure hcl_trans h
  have hdia_cl : PolyFormula.dia .closure ψ ∈ Δ := by
    rw [hΔ_eq] at hdia ⊢; rcases hdia with ⟨l, hl, χ, hχ, hEq | hEq⟩
    · cases l with
      | nil =>
        simp only [List.map_nil, PolyFormula.diaList_nil] at hEq
        exact ⟨[], Or.inl rfl, ψ, hΓsub.dia (hEq ▸ hχ), Or.inr (by simp)⟩
      | cons t tl =>
        simp only [List.map_cons, PolyFormula.diaList_cons, PolyFormula.dia.injEq] at hEq
        rcases hEq with ⟨_, rfl⟩
        exact ⟨tl, tail_mem_boundedSumLists hApos hl, χ, hχ, Or.inr rfl⟩
    · cases hEq
  induction n generalizing x y with
  | zero =>
    obtain ⟨x', y', hx', hy', hxy'⟩ := hn.elim id (minFilteredRel_symm (hDr_symm r))
    exact (hx' _ hdia).mp (hdist_cl r ψ x' ⟨y', hxy', (hy' (.dia .closure ψ) hdia_cl).mpr hy⟩)
  | succ n ih =>
    rcases hn with ⟨q, hxq, hqy⟩ | ⟨q, hyq, hqx⟩
    · obtain ⟨z, rfl⟩ := Quotient.exists_rep q; obtain ⟨w, hyw, hw⟩ := hy
      exact ih hxq (hcl_max _ _ (Relation.TransGen.trans hqy
        (Relation.TransGen.single (minFilteredRel_of_rel hyw))) ψ hdia_cl (hΔsub.dia hdia_cl) hw)
    · obtain ⟨z, rfl⟩ := Quotient.exists_rep q
      exact fmp_dia_closure_up hDr_symm hDr_cl hqx hdia (ih (rClosureGrade_symm preceq _ n hyq) hy)

private lemma fmp_diaList_max_of_step {ι : Type} {A : Set ℝ} (hApos : ∀ r ∈ A, 0 < r)
    (f : A → ι) {X : Type} {R : ι → X → X → Prop} {v : ℕ → Set X}
    {Γ Δ : Set (PolyFormula ι ℕ)} (hΓΔ : Γ ⊆ Δ)
    (hstep : ∀ (t : A) (tl : List A) (χ : PolyFormula ι ℕ), t :: tl ∈ boundedSumLists A → χ ∈ Γ →
      PolyFormula.dia (f t) (PolyFormula.diaList (tl.map f) χ) ∈ Δ)
    {S : A → Quotient (gammaSetoid R v Δ) → Quotient (gammaSetoid R v Δ) → Prop}
    (hS : ∀ (t : A) {x y : X} {ψ : PolyFormula ι ℕ},
      S t (Quotient.mk (gammaSetoid R v Δ) x) (Quotient.mk (gammaSetoid R v Δ) y) →
      PolyFormula.dia (f t) ψ ∈ Δ → Satisfies R v y ψ → Satisfies R v x (.dia (f t) ψ))
    (l : List A) (hl : l ∈ boundedSumLists A) {x y : X} {χ : PolyFormula ι ℕ} (hχ : χ ∈ Γ)
    (hxy : relList S l (Quotient.mk (gammaSetoid R v Δ) x) (Quotient.mk (gammaSetoid R v Δ) y))
    (hy : Satisfies R v y χ) : Satisfies R v x (PolyFormula.diaList (l.map f) χ) := by
  induction l generalizing x with
  | nil =>
    simp only [List.map_nil, PolyFormula.diaList_nil]; simp only [relList_nil] at hxy
    exact (Quotient.exact hxy χ (hΓΔ hχ)).mpr hy
  | cons t tl ih =>
    simp only [List.map_cons, PolyFormula.diaList_cons]
    simp only [relList_cons, relComp_iff] at hxy
    obtain ⟨q, hxq, hqy⟩ := hxy; obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    exact hS t hxq (hstep t tl χ hl hχ) (ih (tail_mem_boundedSumLists hApos hl) hqy)

/-- Finite model property for `logicAdd (MetrDiaLogic A) (ADiaCon A a)` when `A` is a finite set
of positive real numbers. Returns a finite nonempty frame `F` validating the logic, satisfying `φ`,
and carrying all canonical metric-topological frame conditions (`F .univ = fun _ _ ↦ True`,
preorder `F .closure`, reflexive symmetric `F (.dist r)` with `F (.dist r) ∘ F .closure ⊆
F (.dist r)` and the triangle composition property, and `FrameConnected (F a)`). -/
theorem fmp_metrDiaLogic_add_con {A : Set ℝ} (hAfin : A.Finite) (hApos : ∀ r ∈ A, 0 < r)
    (a : ADiaMod A) {φ : PolyFormula (ADiaMod A) ℕ}
    (hφ : φ.neg ∉ logicAdd (MetrDiaLogic A) (ADiaCon A a)) :
    ∃ (W : Type) (F : ADiaMod A → W → W → Prop),
      Finite W ∧ Nonempty W ∧ F .univ = (fun _ _ ↦ True) ∧
      (∀ x : W, F .closure x x) ∧
      (∀ x y z : W, F .closure x y → F .closure y z → F .closure x z) ∧
      (∀ (r : A), (∀ x : W, F (.dist r) x x) ∧
        (∀ x y : W, F (.dist r) x y → F (.dist r) y x) ∧
        (∀ x y z : W, F (.dist r) x y → F .closure y z → F (.dist r) x z)) ∧
      (∀ (l : List A) (r : A), (l.map Subtype.val).sum ≤ r.val →
        ∀ x y : W, relList (fun t ↦ F (.dist t)) l x y → F (.dist r) x y) ∧
      FrameConnected (F a) ∧
      ValidSetOnFrame F (logicAdd (MetrDiaLogic A) (ADiaCon A a)) ∧
      SatisfiableOnFrame F φ := by
  classical
  let Ax : Set (PolyFormula (ADiaMod A) ℕ) := MetrDiaAx A ∪ {ADiaCon A a}
  have hL_eq : logicAdd (MetrDiaLogic A) (ADiaCon A a) = NormalLogicGen Ax := by
    rw [metrDiaLogic_def, logicAdd_def, normalLogicGen_union_eq]
  obtain ⟨M₀, hM₀, hφM₀⟩ := exists_mcs_of_consistent
    (by rwa [consistent_iff, ← mem_normalLogicGen_iff, ← hL_eq] : Consistent Ax φ)
  let x₀ : MCS Ax := ⟨M₀, hM₀⟩
  have hMetrAx : (MetrAx A).image (PolyFormula.mapMod AMod.toADiaMod) ⊆ Ax :=
    fun _ hψ ↦ Set.mem_union_left _ (by rw [metrDiaAx_def]; exact Or.inl (Or.inl hψ))
  have hMetrDiaAx : MetrDiaAx A ⊆ Ax := Set.subset_union_left
  obtain ⟨hUrefl, hUtrans, hUsymm, hDrefl_c, hDsymm_c, hDuniv_c⟩ :=
    canonRel_metrAx_props AMod.toADiaMod hMetrAx hApos
  have hclosed : ∀ (i : ADiaMod A) (x y : MCS Ax),
      canonRel Ax .univ x₀ x → canonRel Ax i x y → canonRel Ax .univ x₀ y := fun i _ _ hx hxy ↦
    match i with
    | .univ => hUtrans _ _ _ hx hxy
    | .closure =>
      hUtrans _ _ _ hx (canonRel_le_of_ax (hMetrDiaAx (by rw [metrDiaAx_def]; simp)) hxy)
    | .dist r => hUtrans _ _ _ hx (hDuniv_c r _ _ hxy)
  let X := GenWorld Ax .univ x₀; let R := genRel Ax .univ x₀; let v := genVal Ax .univ x₀
  have hRuniv : R .univ = fun _ _ ↦ True := funext fun x ↦ funext fun y ↦
    propext ⟨fun _ ↦ trivial, fun _ ↦ hUtrans _ _ _ (hUsymm _ _ x.2) y.2⟩
  have hRcl_refl : ∀ x : X, R .closure x x := fun x ↦
    canonRel_refl_of_ax (hMetrDiaAx (by rw [metrDiaAx_def]; simp)) x.1
  have hDr_refl : ∀ (r : A) (x : X), R (.dist r) x x := fun r x ↦ hDrefl_c r x.1
  have hDr_symm : ∀ (r : A) (x y : X), R (.dist r) x y → R (.dist r) y x :=
    fun r _ _ ↦ hDsymm_c r _ _
  have hDr_cl : ∀ (r : A) (x y z : X), R (.dist r) x y → R .closure y z → R (.dist r) x z :=
    fun r _ _ _ ↦ canonRel_comp_le_of_ax (hMetrDiaAx (by rw [metrDiaAx_def]; exact Or.inr ⟨r, rfl⟩))
  have hM_valid : ∀ ψ ∈ NormalLogicGen Ax, ValidInModel R v ψ := fun ψ hψ x ↦
    (genRel_satisfies_iff hclosed x ψ).mpr ((canon_truth_lemma x.1 ψ).mpr
      (x.1.2.mem_of_derives (mem_normalLogicGen_iff.mp hψ)))
  let Γ := φ.subformulaSet; have hΓsub := isSubClosed_subformulaSet φ
  let V := boundedSumLists A; have hVfin := finite_boundedSumLists hAfin hApos
  let Δ : Set (PolyFormula (ADiaMod A) ℕ) := {ψ | ∃ l ∈ V, ∃ χ ∈ Γ,
    ψ = PolyFormula.diaList (l.map ADiaMod.dist) χ ∨
    ψ = .dia .closure (PolyFormula.diaList (l.map ADiaMod.dist) χ)}
  have hΓΔ : Γ ⊆ Δ := fun χ hχ ↦ ⟨[], Or.inl rfl, χ, hχ, Or.inl (by simp)⟩
  have hΔsub := isSubClosed_diaList_set hApos hΓsub
  have hΔfin : Δ.Finite :=
    (((hVfin.prod φ.finite_subformulaSet).image (fun p ↦ PolyFormula.diaList (p.1.map ADiaMod.dist)
      p.2)).union ((hVfin.prod φ.finite_subformulaSet).image (fun p ↦
        PolyFormula.dia .closure (PolyFormula.diaList (p.1.map ADiaMod.dist) p.2)))).subset (by
      rintro ψ ⟨l, hl, χ, hχ, rfl | rfl⟩
      · exact Or.inl ⟨(l, χ), ⟨hl, hχ⟩, rfl⟩
      · exact Or.inr ⟨(l, χ), ⟨hl, hχ⟩, rfl⟩)
  let s := gammaSetoid R v Δ; let W : Type := Quotient s
  have hWfin : Finite W := finite_quotient_of_finite_gamma (R := R) (V := v) hΔfin
  let x₀_gen : X := ⟨x₀, hUrefl x₀⟩; let R_sim := minFilteredRel s (R .closure)
  let E_r := fun r ↦ minFilteredRel s (R (.dist r)); let F := aDiaClosure A R_sim E_r
  have hR_sim_refl : ∀ q : W, R_sim q q := minFilteredRel_refl hRcl_refl
  have hE_r_refl : ∀ (r : A) (q : W), E_r r q q := fun r ↦ minFilteredRel_refl (hDr_refl r)
  have hFuniv : F .univ = fun _ _ ↦ True := aDiaClosure_univ A R_sim E_r
  have hFcl_refl : ∀ q : W, F .closure q q := fun q ↦ Relation.TransGen.single (hR_sim_refl q)
  have hFdist_symm : ∀ (r : A) (p q : W), F (.dist r) p q → F (.dist r) q p := fun r _ _ h ↦
    aClosure_symm (S := fun t ↦ rClosure (F .closure) (E_r t)) (fun _ _ _ ↦ rClosure_symm) h
  have hFdist_cl : ∀ (r : A) (p q w : W), F (.dist r) p q → F .closure q w → F (.dist r) p w := by
    intro r p q w ⟨l, hl, hpl⟩ hqw; by_cases hl0 : l = []
    · subst hl0; simp only [relList_nil] at hpl; subst hpl
      exact subset_aClosure (rClosure_comp_sub ⟨p, rClosure_refl (hE_r_refl r) p, hqw⟩)
    · exact ⟨l, hl, relList_rClosure_comp_sub hl0 hpl hqw⟩
  have hFconn : FrameConnected (F a) := by
    have hLnorm := isNormalLogic_normalLogicGen Ax
    have hcon_mem := subset_normalLogicGen Ax (Set.mem_union_right _ rfl)
    cases a with
    | univ => exact fun _ _ ↦ Relation.ReflTransGen.single (Or.inl (by simp [hFuniv]))
    | closure =>
      exact frameConnected_of_filtration_con v hΔfin hRuniv
        (fun _ _ h ↦ Relation.TransGen.single h) hLnorm hM_valid
        (Or.inl (by simpa [ADiaCon_closure] using hcon_mem))
    | dist r =>
      exact frameConnected_of_filtration_con v hΔfin hRuniv
        (fun _ _ h ↦ subset_aClosure (subset_rClosure h)) hLnorm hM_valid
        (Or.inr (by simpa [ADiaCon_dist] using hcon_mem))
  have hFcon : ValidOnFrame F (ADiaCon A a) := match a with
    | .univ => (frameConnected_iff_validOnFrame_conSymm hFuniv
        (fun _ _ h ↦ by simp [hFuniv] at h ⊢)).mp hFconn
    | .closure => (frameConnected_iff_validOnFrame_conTop hFuniv hFcl_refl).mp hFconn
    | .dist r => (frameConnected_iff_validOnFrame_conSymm hFuniv (hFdist_symm r)).mp hFconn
  have hcl_trans : ∀ ψ, ValidInModel R v ((PolyFormula.dia .closure (.dia .closure ψ)).imp
      (.dia .closure ψ)) := fun ψ ↦ by
    have hax : PolyFormula.imp (.dia .closure (.dia .closure p0)) (.dia .closure p0) ∈
        NormalLogicGen Ax := subset_normalLogicGen Ax (Set.mem_union_left _
      (by rw [metrDiaAx_def]; simp))
    simpa [p0_def] using hM_valid _ ((isNormalLogic_normalLogicGen Ax).2.2.2.2.1 _ (fun _ ↦ ψ) hax)
  have hdist_cl : ∀ (r : A) ψ, ValidInModel R v ((PolyFormula.dia (.dist r) (.dia .closure ψ)).imp
      (.dia (.dist r) ψ)) := fun r ψ ↦ by
    have hax : PolyFormula.imp (.dia (.dist r) (.dia .closure p0)) (.dia (.dist r) p0) ∈
        NormalLogicGen Ax := subset_normalLogicGen Ax (Set.mem_union_left _ (by
      rw [metrDiaAx_def]; exact Or.inr ⟨r, rfl⟩))
    simpa [p0_def] using hM_valid _ ((isNormalLogic_normalLogicGen Ax).2.2.2.2.1 _ (fun _ ↦ ψ) hax)
  let vhat : ℕ → Set W := fun p ↦ Quotient.mk s '' v p
  have hfilt : IsFiltration R v Γ s F vhat := by
    refine ⟨fun _ _ hxy ψ hψ ↦ hxy ψ (hΓΔ hψ), fun _ _ ↦ rfl, ?_, ?_⟩
    · intro i _ _ hpq; cases i with
      | univ => simp [hFuniv]
      | closure => exact Relation.TransGen.single hpq
      | dist _ => exact subset_aClosure (subset_rClosure hpq)
    · intro i p q hpq; obtain ⟨x, rfl⟩ := Quotient.exists_rep p
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q; cases i with
      | univ => intro _ _ _ hy; exact ⟨y, by simp [hRuniv], hy⟩
      | closure =>
        exact maxFilteredRel_mono_gamma hΓΔ
          (transGen_minFilteredRel_le_maxFilteredRel ADiaMod.closure hcl_trans hpq)
      | dist r =>
        intro ψ _ hψ hy; obtain ⟨l, hl, hxy⟩ := hpq
        have hlV : l ∈ V := by
          by_cases hl0 : l = []
          · subst hl0; exact Or.inl rfl
          · exact Or.inr ⟨r, hl⟩
        have hlist := fmp_diaList_max_of_step hApos ADiaMod.dist hΓΔ
          (fun t tl χ htl hχ ↦ ⟨t :: tl, htl, χ, hχ, Or.inl (by simp)⟩)
          (fun t _ _ _ ⟨n, hn⟩ hdia hy' ↦ fmp_dia_rClosure_grade_max hApos hΓsub hΔsub rfl
            hDr_symm hDr_cl hcl_trans hdist_cl t n hn hdia ⟨_, hRcl_refl _, hy'⟩) l hlV hψ hxy hy
        have hax : ((PolyFormula.diaList (l.map AMod.dist) p0).imp (.dia (.dist r) p0)).mapMod
            AMod.toADiaMod ∈ NormalLogicGen Ax := subset_normalLogicGen Ax (Set.mem_union_left _ (by
          rw [metrDiaAx_def]; exact Or.inl (Or.inl (Set.mem_image_of_mem _ (by
            rw [metrAx_def]; exact Or.inr ⟨r, Or.inr (Or.inr ⟨l, hl, rfl⟩)⟩)))))
        have hsub := hM_valid _ ((isNormalLogic_normalLogicGen Ax).2.2.2.2.1 _ (fun _ ↦ ψ) hax) x
        simp only [p0_def, PolyFormula.mapMod_imp, PolyFormula.mapMod_diaList, List.map_map,
          Function.comp_def, AMod.toADiaMod_dist, PolyFormula.mapMod_dia, PolyFormula.mapMod_var,
          PolyFormula.subst_imp, PolyFormula.subst_diaList, PolyFormula.subst_dia,
          PolyFormula.subst_var] at hsub
        exact hsub hlist
  have hFvalid : ValidSetOnFrame F (logicAdd (MetrDiaLogic A) (ADiaCon A a)) := by
    rw [hL_eq]; exact validSetOnFrame_logicAdd_of
      (aDiaClosure_validSetOnFrame_metrDiaAx hR_sim_refl hE_r_refl) hFcon
  exact ⟨W, F, hWfin, ⟨Quotient.mk s x₀_gen⟩, hFuniv, hFcl_refl,
    fun _ _ _ ↦ Relation.TransGen.trans,
    fun r ↦ ⟨fun q ↦ subset_aClosure (rClosure_refl (hE_r_refl r) q), hFdist_symm r, hFdist_cl r⟩,
    fun _ _ hl _ _ ↦ relList_aClosure_le hl, hFconn, hFvalid,
    ⟨vhat, Quotient.mk s x₀_gen, (filtration_lemma hΓsub hfilt x₀_gen φ.self_mem_subformulaSet).mp
      ((genRel_satisfies_iff hclosed x₀_gen φ).mpr ((canon_truth_lemma x₀ φ).mpr hφM₀))⟩⟩

/-- Consistent-formula form of the finite model property for `MetrDiaAx A ∪ {ADiaCon A a}`. -/
theorem fmp_metrDiaLogic_add_con_of_consistent {A : Set ℝ} (hAfin : A.Finite)
    (hApos : ∀ r ∈ A, 0 < r) (a : ADiaMod A) {φ : PolyFormula (ADiaMod A) ℕ}
    (hφ : Consistent (MetrDiaAx A ∪ {ADiaCon A a}) φ) :
    ∃ (W : Type) (F : ADiaMod A → W → W → Prop),
      Finite W ∧ Nonempty W ∧ F .univ = (fun _ _ ↦ True) ∧ (∀ x : W, F .closure x x) ∧
      (∀ x y z : W, F .closure x y → F .closure y z → F .closure x z) ∧
      (∀ (r : A), (∀ x : W, F (.dist r) x x) ∧ (∀ x y : W, F (.dist r) x y → F (.dist r) y x) ∧
        (∀ x y z : W, F (.dist r) x y → F .closure y z → F (.dist r) x z)) ∧
      (∀ (l : List A) (r : A), (l.map Subtype.val).sum ≤ r.val →
        ∀ x y : W, relList (fun t ↦ F (.dist t)) l x y → F (.dist r) x y) ∧
      FrameConnected (F a) ∧ ValidSetOnFrame F (logicAdd (MetrDiaLogic A) (ADiaCon A a)) ∧
      SatisfiableOnFrame F φ :=
  fmp_metrDiaLogic_add_con hAfin hApos a
    ((consistent_iff_neg_not_mem_logicAdd (MetrDiaAx A) (ADiaCon A a) φ).mp hφ)

/-- Finite model property for `logicAdd (MetrLogic A) (ACon A a)` when `A` is a finite set of
positive real numbers. Returns a finite nonempty frame `F` validating the logic, satisfying `φ`,
and carrying all canonical metric frame conditions (`F .univ = fun _ _ ↦ True`, reflexive
symmetric `F (.dist r)`, the triangle composition property, and `FrameConnected (F (.dist a))`). -/
theorem fmp_metrLogic_add_con {A : Set ℝ} (hAfin : A.Finite) (hApos : ∀ r ∈ A, 0 < r) (a : A)
    {φ : PolyFormula (AMod A) ℕ} (hφ : φ.neg ∉ logicAdd (MetrLogic A) (ACon A a)) :
    ∃ (W : Type) (F : AMod A → W → W → Prop),
      Finite W ∧ Nonempty W ∧ F .univ = (fun _ _ ↦ True) ∧
      (∀ r : A, (∀ x : W, F (.dist r) x x) ∧ (∀ x y : W, F (.dist r) x y → F (.dist r) y x)) ∧
      (∀ (l : List A) (r : A), (l.map Subtype.val).sum ≤ r.val →
        ∀ x y : W, relList (fun t ↦ F (.dist t)) l x y → F (.dist r) x y) ∧
      FrameConnected (F (.dist a)) ∧ ValidSetOnFrame F (logicAdd (MetrLogic A) (ACon A a)) ∧
      SatisfiableOnFrame F φ := by
  classical
  let Ax : Set (PolyFormula (AMod A) ℕ) := MetrAx A ∪ {ACon A a}
  have hL_eq : logicAdd (MetrLogic A) (ACon A a) = NormalLogicGen Ax := by
    rw [metrLogic_def, logicAdd_def, normalLogicGen_union_eq]
  obtain ⟨M₀, hM₀, hφM₀⟩ := exists_mcs_of_consistent
    (by rwa [consistent_iff, ← mem_normalLogicGen_iff, ← hL_eq] : Consistent Ax φ)
  let x₀ : MCS Ax := ⟨M₀, hM₀⟩
  have hMetrAx : (MetrAx A).image (PolyFormula.mapMod id) ⊆ Ax := by
    rintro _ ⟨χ, hχ, rfl⟩; rw [PolyFormula.mapMod_id]; exact Set.mem_union_left _ hχ
  obtain ⟨hUrefl, hUtrans, hUsymm, hDrefl_c, hDsymm_c, hDuniv_c⟩ :=
    canonRel_metrAx_props id hMetrAx hApos
  have hclosed : ∀ (i : AMod A) (x y : MCS Ax),
      canonRel Ax .univ x₀ x → canonRel Ax i x y → canonRel Ax .univ x₀ y := fun i _ _ hx hxy ↦
    match i with | .univ => hUtrans _ _ _ hx hxy | .dist r => hUtrans _ _ _ hx (hDuniv_c r _ _ hxy)
  let X := GenWorld Ax .univ x₀; let R := genRel Ax .univ x₀; let v := genVal Ax .univ x₀
  have hRuniv : R .univ = fun _ _ ↦ True := funext fun x ↦ funext fun y ↦
    propext ⟨fun _ ↦ trivial, fun _ ↦ hUtrans _ _ _ (hUsymm _ _ x.2) y.2⟩
  have hDr_refl : ∀ (r : A) (x : X), R (.dist r) x x := fun r x ↦ hDrefl_c r x.1
  have hDr_symm : ∀ (r : A) (x y : X), R (.dist r) x y → R (.dist r) y x :=
    fun r _ _ ↦ hDsymm_c r _ _
  have hM_valid : ∀ ψ ∈ NormalLogicGen Ax, ValidInModel R v ψ := fun ψ hψ x ↦
    (genRel_satisfies_iff hclosed x ψ).mpr ((canon_truth_lemma x.1 ψ).mpr
      (x.1.2.mem_of_derives (mem_normalLogicGen_iff.mp hψ)))
  let Γ := φ.subformulaSet; have hΓsub := isSubClosed_subformulaSet φ
  let V := boundedSumLists A; have hVfin := finite_boundedSumLists hAfin hApos
  let Δ : Set (PolyFormula (AMod A) ℕ) :=
    {ψ | ∃ l ∈ V, ∃ χ ∈ Γ, ψ = PolyFormula.diaList (l.map AMod.dist) χ}
  have hΓΔ : Γ ⊆ Δ := fun χ hχ ↦ ⟨[], Or.inl rfl, χ, hχ, by simp⟩
  have hΔsub := isSubClosed_diaList_base hApos AMod.dist hΓsub
  have hΔfin : Δ.Finite := ((hVfin.prod φ.finite_subformulaSet).image (fun p ↦
    PolyFormula.diaList (p.1.map AMod.dist) p.2)).subset (by
    rintro ψ ⟨l, hl, χ, hχ, rfl⟩; exact ⟨(l, χ), ⟨hl, hχ⟩, rfl⟩)
  let s := gammaSetoid R v Δ; let W : Type := Quotient s
  have hWfin : Finite W := finite_quotient_of_finite_gamma (R := R) (V := v) hΔfin
  let x₀_gen : X := ⟨x₀, hUrefl x₀⟩; let E_r := fun r ↦ minFilteredRel s (R (.dist r))
  let F := aFrameClosure A E_r; have hFuniv : F .univ = fun _ _ ↦ True := aFrameClosure_univ A E_r
  have hFdist_symm : ∀ (r : A) (p q : W), F (.dist r) p q → F (.dist r) q p := fun r _ _ h ↦
    aClosure_symm (fun _ _ _ h' ↦ h'.symm) h
  have hFconn : FrameConnected (F (.dist a)) := frameConnected_of_filtration_con v hΔfin hRuniv
    (fun _ _ h ↦ subset_aClosure (Or.inl h)) (isNormalLogic_normalLogicGen Ax) hM_valid
    (Or.inr (by simpa [ACon_def] using subset_normalLogicGen Ax (Set.mem_union_right _ rfl)))
  let vhat : ℕ → Set W := fun p ↦ Quotient.mk s '' v p
  have hfilt : IsFiltration R v Γ s F vhat := by
    refine ⟨fun _ _ hxy ψ hψ ↦ hxy ψ (hΓΔ hψ), fun _ _ ↦ rfl, ?_, ?_⟩
    · intro i _ _ hpq; cases i with
      | univ => simp [hFuniv] | dist _ => exact subset_aClosure (.inl hpq)
    · intro i p q hpq; obtain ⟨x, rfl⟩ := Quotient.exists_rep p
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q; cases i with
      | univ => intro _ _ _ hy; exact ⟨y, by simp [hRuniv], hy⟩
      | dist r =>
        intro ψ _ hψ hy; obtain ⟨l, hl, hxy⟩ := hpq
        have hlV : l ∈ V := by
          by_cases hl0 : l = []
          · subst hl0; exact Or.inl rfl
          · exact Or.inr ⟨r, hl⟩
        have hlist := fmp_diaList_max_of_step hApos AMod.dist hΓΔ
          (fun t tl χ htl hχ ↦ ⟨t :: tl, htl, χ, hχ, by simp⟩)
          (fun t _ _ ψ hstep hdia hy' ↦ (maxFilteredRel_mk R v Δ s (fun _ _ h ↦ h) (.dist t) _ _).mp
            (minFilteredRel_le_maxFilteredRel (R := R) (V := v) (Γ := Δ) (fun _ _ h ↦ h)
              (hstep.elim id (fun h ↦ minFilteredRel_symm (hDr_symm t) h)))
            ψ hdia (hΔsub.dia hdia) hy') l hlV hψ hxy hy
        have hax : (PolyFormula.diaList (l.map AMod.dist) p0).imp (.dia (.dist r) p0) ∈
            NormalLogicGen Ax := subset_normalLogicGen Ax (Set.mem_union_left _ (by
          rw [metrAx_def]; exact Or.inr ⟨r, Or.inr (Or.inr ⟨l, hl, rfl⟩)⟩))
        have hsub := hM_valid _ ((isNormalLogic_normalLogicGen Ax).2.2.2.2.1 _ (fun _ ↦ ψ) hax) x
        simp only [p0_def, PolyFormula.subst_imp, PolyFormula.subst_diaList, PolyFormula.subst_dia,
          PolyFormula.subst_var] at hsub
        exact hsub hlist
  have hFvalid : ValidSetOnFrame F (logicAdd (MetrLogic A) (ACon A a)) := by
    rw [hL_eq]; exact validSetOnFrame_logicAdd_of (aFrameClosure_validSetOnFrame_metrAx E_r)
      ((frameConnected_iff_validOnFrame_conSymm hFuniv (hFdist_symm a)).mp hFconn)
  exact ⟨W, F, hWfin, ⟨Quotient.mk s x₀_gen⟩, hFuniv,
    fun r ↦ ⟨fun q ↦ subset_aClosure (Or.inl (minFilteredRel_refl (hDr_refl r) q)), hFdist_symm r⟩,
    fun _ _ hl _ _ ↦ relList_aClosure_le hl, hFconn, hFvalid,
    ⟨vhat, Quotient.mk s x₀_gen, (filtration_lemma hΓsub hfilt x₀_gen φ.self_mem_subformulaSet).mp
      ((genRel_satisfies_iff hclosed x₀_gen φ).mpr ((canon_truth_lemma x₀ φ).mpr hφM₀))⟩⟩

/-- Consistent-formula form of the finite model property for `MetrAx A ∪ {ACon A a}`. -/
theorem fmp_metrLogic_add_con_of_consistent {A : Set ℝ} (hAfin : A.Finite)
    (hApos : ∀ r ∈ A, 0 < r) (a : A) {φ : PolyFormula (AMod A) ℕ}
    (hφ : Consistent (MetrAx A ∪ {ACon A a}) φ) :
    ∃ (W : Type) (F : AMod A → W → W → Prop),
      Finite W ∧ Nonempty W ∧ F .univ = (fun _ _ ↦ True) ∧
      (∀ r : A, (∀ x : W, F (.dist r) x x) ∧ (∀ x y : W, F (.dist r) x y → F (.dist r) y x)) ∧
      (∀ (l : List A) (r : A), (l.map Subtype.val).sum ≤ r.val →
        ∀ x y : W, relList (fun t ↦ F (.dist t)) l x y → F (.dist r) x y) ∧
      FrameConnected (F (.dist a)) ∧ ValidSetOnFrame F (logicAdd (MetrLogic A) (ACon A a)) ∧
      SatisfiableOnFrame F φ :=
  fmp_metrLogic_add_con hAfin hApos a
    ((consistent_iff_neg_not_mem_logicAdd (MetrAx A) (ACon A a) φ).mp hφ)

end FiniteModelProperty

end MetricModalLogic
