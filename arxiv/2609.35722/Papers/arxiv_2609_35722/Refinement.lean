module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankur Singha, Jacob Finkenrath, Karl
   Jansen, Vipul Arora, Shinichi Nakajima, "Multilevel Plaquette-Space Sampling for Lattice
   Gauge Theories with Local Constraint Solves", arXiv:2609.35722 (v1),
   https://arxiv.org/abs/2609.35722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.RepresentationTheory.SU2.Borel
public import Papers.arxiv_2609_35722.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Topology.Instances.Matrix

/-!
# Anisotropic Lattice Refinement, Plaquette Completion, and Multilevel Exactness

This module formalizes the anisotropic single-direction lattice refinement, link decimation,
odd-site gauge fixing, unit Haar Jacobian preservation, four-class plaquette completion,
spanning-tree chain induction, $U(1)$ coboundary intertwining, and two-dimensional $2 \times 2$
block refinement from `arXiv:2609.35722v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35722.doubleExtent`, `Papers.arxiv_2609_35722.embedEven`,
  `Papers.arxiv_2609_35722.embedOdd`, `Papers.arxiv_2609_35722.siteParityEquiv`:
  anisotropic lattice doubling along a single coordinate direction and even/odd site partition.
- `Papers.arxiv_2609_35722.decimateLinks`, `Papers.arxiv_2609_35722.refineLinks`,
  `Papers.arxiv_2609_35722.refinementGaugeEquiv`: link decimation, link refinement, and the
  exact bijection on refinement-gauge link fields.
- `Papers.arxiv_2609_35722.oddSiteGauge`,
  `Papers.arxiv_2609_35722.measurePreserving_refineNonFixedLinks`: existence and uniqueness of
  odd-site gauge fixing and unit Haar Jacobian preservation.
- `Papers.arxiv_2609_35722.plaquette_refineLinks_even`,
  `Papers.arxiv_2609_35722.plaquette_refineLinks_odd_partner`,
  `Papers.arxiv_2609_35722.plaquette_refineLinks_even_transverse`,
  `Papers.arxiv_2609_35722.plaquette_refineLinks_odd_transverse`: four-class plaquette
  completion formulas and coarse plaquette blocking identities.
- `Papers.arxiv_2609_35722.refineFixedLinks`, `Papers.arxiv_2609_35722.IsTreeGaugeFixable`:
  inductive preservation of maximal spanning-tree gauge fixing across refinement chains.
- `Papers.arxiv_2609_35722.angleBlockMap`, `Papers.arxiv_2609_35722.cubeBlockMap`,
  `Papers.arxiv_2609_35722.cubeCoboundary_angleBlockMap`,
  `Papers.arxiv_2609_35722.planeFluxSum_angleBlockMap`: $U(1)$ linear plaquette blocking,
  coboundary intertwining, and two-torus plane-flux preservation.
- `Papers.arxiv_2609_35722.block2dParamEquiv`,
  `Papers.arxiv_2609_35722.measurePreserving_block2dParamEquiv`: two-dimensional $2 \times 2$
  block refinement identities and Haar-preserving sequential reparametrization.

## Source correspondence

- `main/02_method.tex` (`eq:refine_ml`, `fig:refine`)
- `appendix/04_refinement.tex` (`app:refine`, `eq:coords`, `eq:block`, `eq:classes`,
  `eq:levelcount`, `eq:rowK`, `eq:decimate`, `eq:refine`, `app:refine.exact`, `app:refine.chain`,
  `eq:tree_count`, `app:blocking`, `eq:intertwine`, `app:block2d`, `eq:block2d`, `eq:refine2d`,
  `eq:su2_block`)
- `figures/fig_refine_plq.tex`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35722

open MeasureTheory BigOperators

/-! ### Anisotropic Lattice Doubling and Even/Odd Site Partition -/

/-- Anisotropic lattice extent obtained by doubling coordinate `μ` while keeping all transverse
extents `ν ≠ μ` unchanged. -/
def doubleExtent {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) : Fin d → ℕ :=
  Function.update L μ (2 * L μ)

theorem doubleExtent_def {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) :
    doubleExtent L μ = Function.update L μ (2 * L μ) := by rfl

@[simp, grind =]
theorem doubleExtent_self {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) :
    doubleExtent L μ μ = 2 * L μ := by simp [doubleExtent]

@[simp, grind =]
theorem doubleExtent_of_ne {d : ℕ} (L : Fin d → ℕ) {μ ν : Fin d} (h : ν ≠ μ) :
    doubleExtent L μ ν = L ν := by simp [doubleExtent, h]

/-- Positivity (`NeZero`) of every coordinate extent under `doubleExtent L μ`. -/
instance instNeZeroDoubleExtent {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ α : Fin d) : NeZero (doubleExtent L μ α) := by
  rcases eq_or_ne α μ with rfl | h
  · rw [doubleExtent_self]
    exact ⟨Nat.mul_ne_zero (by decide) (NeZero.ne (L α))⟩
  · rw [doubleExtent_of_ne L h]
    infer_instance

/-- Doubling a single coordinate extent `μ` doubles the total lattice site volume. -/
theorem latticeVolume_doubleExtent (d : ℕ) (L : Fin d → ℕ) (μ : Fin d) :
    latticeVolume d (doubleExtent L μ) = 2 * latticeVolume d L := by
  rw [latticeVolume_def, latticeVolume_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ),
    ← Finset.mul_prod_erase Finset.univ L (Finset.mem_univ μ), doubleExtent_self, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun ν hν ↦ doubleExtent_of_ne L (Finset.ne_of_mem_erase hν)

private lemma val_cast_zmod {m n : ℕ} (h : m = n) (z : ZMod m) :
    (cast (congrArg ZMod h) z).val = z.val := by subst h; rfl

private lemma cast_zmod_add_one {m n : ℕ} (h : m = n) (z : ZMod m) :
    cast (congrArg ZMod h) (z + 1) = cast (congrArg ZMod h) z + 1 := by subst h; rfl

private lemma cast_zmod_zero {m n : ℕ} (h : m = n) :
    cast (congrArg ZMod h) (0 : ZMod m) = 0 := by subst h; rfl

/-- Embedding of coarse sites $X \mapsto 2X$ into the $\mu$-even slice of the anisotropically
doubled lattice `TorusSite d (doubleExtent L μ)`. -/
def embedEven {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) (X : TorusSite d L) :
    TorusSite d (doubleExtent L μ) :=
  fun α ↦
    if h : α = μ then
      ((2 * ZMod.val (X μ) : ℕ) : ZMod (doubleExtent L μ α))
    else
      cast (congrArg ZMod (doubleExtent_of_ne L h).symm) (X α)

/-- Embedding of coarse sites $X \mapsto 2X + \hat\mu$ into the $\mu$-odd slice of the
anisotropically doubled lattice `TorusSite d (doubleExtent L μ)`. -/
def embedOdd {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) (X : TorusSite d L) :
    TorusSite d (doubleExtent L μ) :=
  shift (embedEven L μ X) μ

theorem embedOdd_def {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) (X : TorusSite d L) :
    embedOdd L μ X = shift (embedEven L μ X) μ := by rfl

theorem embedEven_apply_self {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) (X : TorusSite d L) :
    embedEven L μ X μ = ((2 * ZMod.val (X μ) : ℕ) : ZMod (doubleExtent L μ μ)) := by
  simp [embedEven]

theorem embedEven_apply_of_ne {d : ℕ} (L : Fin d → ℕ) {μ ν : Fin d} (h : ν ≠ μ)
    (X : TorusSite d L) :
    embedEven L μ X ν = cast (congrArg ZMod (doubleExtent_of_ne L h).symm) (X ν) := by
  simp [embedEven, h]

theorem embedOdd_apply_self {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) (X : TorusSite d L) :
    embedOdd L μ X μ = embedEven L μ X μ + 1 := by
  rw [embedOdd_def, shift_apply_self]

theorem embedOdd_apply_of_ne {d : ℕ} (L : Fin d → ℕ) {μ ν : Fin d} (h : ν ≠ μ)
    (X : TorusSite d L) :
    embedOdd L μ X ν = embedEven L μ X ν := by
  rw [embedOdd_def, shift_apply_of_ne _ h]

@[simp, grind =]
theorem shift_embedEven_self {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) (X : TorusSite d L) :
    shift (embedEven L μ X) μ = embedOdd L μ X := by rfl

@[simp, grind =]
theorem val_embedEven_self {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (X : TorusSite d L) :
    (embedEven L μ X μ).val = 2 * (X μ).val := by
  have hlt : 2 * (X μ).val < doubleExtent L μ μ := by
    rw [doubleExtent_self]; have := ZMod.val_lt (X μ); omega
  rw [embedEven_apply_self, ZMod.val_natCast_of_lt hlt]

@[simp, grind =]
theorem val_embedOdd_self {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (X : TorusSite d L) :
    (embedOdd L μ X μ).val = 2 * (X μ).val + 1 := by
  have hlt : 2 * (X μ).val + 1 < doubleExtent L μ μ := by
    rw [doubleExtent_self]; have := ZMod.val_lt (X μ); omega
  have heq : embedOdd L μ X μ = ((2 * (X μ).val + 1 : ℕ) : ZMod (doubleExtent L μ μ)) := by
    rw [embedOdd_apply_self, embedEven_apply_self, Nat.cast_add, Nat.cast_one]
  rw [heq, ZMod.val_natCast_of_lt hlt]

@[simp, grind =]
theorem embedEven_zero {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) :
    embedEven L μ 0 = 0 := by
  ext α
  rcases eq_or_ne α μ with rfl | h
  · simp [embedEven_apply_self]
  · rw [embedEven_apply_of_ne L h]
    exact cast_zmod_zero (doubleExtent_of_ne L h).symm

theorem embedEven_ne_embedOdd {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (X Y : TorusSite d L) : embedEven L μ X ≠ embedOdd L μ Y := by
  intro h
  have hval := congrArg (fun z : TorusSite d (doubleExtent L μ) ↦ (z μ).val) h
  rw [val_embedEven_self, val_embedOdd_self] at hval
  omega

theorem embedEven_injective {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d) :
    Function.Injective (embedEven L μ) := by
  intro X Y h
  ext α
  apply ZMod.val_injective
  have hα := congrArg (fun z : TorusSite d (doubleExtent L μ) ↦ (z α).val) h
  rcases eq_or_ne α μ with rfl | hμ
  · rw [val_embedEven_self, val_embedEven_self] at hα; omega
  · change (embedEven L μ X α).val = (embedEven L μ Y α).val at hα
    rwa [embedEven_apply_of_ne L hμ, embedEven_apply_of_ne L hμ,
      val_cast_zmod (doubleExtent_of_ne L hμ).symm,
      val_cast_zmod (doubleExtent_of_ne L hμ).symm] at hα

theorem embedOdd_injective {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d) :
    Function.Injective (embedOdd L μ) := by
  intro X Y h
  have h' : shiftEquiv d (doubleExtent L μ) μ (embedEven L μ X) =
      shiftEquiv d (doubleExtent L μ) μ (embedEven L μ Y) := by
    rwa [shiftEquiv_apply, shiftEquiv_apply, shift_embedEven_self, shift_embedEven_self]
  exact embedEven_injective L μ ((shiftEquiv d (doubleExtent L μ) μ).injective h')

/-- Coarse site projection mapping both `embedEven L μ X` and `embedOdd L μ X` to `X`. -/
def coarseSite {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) (x : TorusSite d (doubleExtent L μ)) :
    TorusSite d L :=
  fun α ↦
    if h : α = μ then
      (((x μ).val / 2 : ℕ) : ZMod (L α))
    else
      cast (congrArg ZMod (doubleExtent_of_ne L h)) (x α)

@[simp, grind =]
theorem coarseSite_embedEven {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (X : TorusSite d L) : coarseSite L μ (embedEven L μ X) = X := by
  ext α
  rcases eq_or_ne α μ with rfl | h
  · simp [coarseSite]
  · simp [coarseSite, h, embedEven_apply_of_ne L h]

@[simp, grind =]
theorem coarseSite_embedOdd {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (X : TorusSite d L) : coarseSite L μ (embedOdd L μ X) = X := by
  ext α
  rcases eq_or_ne α μ with rfl | h
  · have hdiv : (2 * (X α).val + 1) / 2 = (X α).val := by omega
    simp [coarseSite, hdiv]
  · simp [coarseSite, h, embedOdd_apply_of_ne L h, embedEven_apply_of_ne L h]

/-- Parity decomposition bijection partitioning fine sites into $\mu$-even and $\mu$-odd slices. -/
def siteParityEquiv {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d) :
    TorusSite d L ⊕ TorusSite d L ≃ TorusSite d (doubleExtent L μ) where
  toFun := Sum.elim (embedEven L μ) (embedOdd L μ)
  invFun x :=
    if (x μ).val % 2 = 0 then Sum.inl (coarseSite L μ x)
    else Sum.inr (coarseSite L μ x)
  left_inv s := by
    rcases s with X | X
    · simp
    · have hmod : (2 * (X μ).val + 1) % 2 = 1 := by omega
      simp [hmod]
  right_inv x := by
    have hxlt2 : (x μ).val < 2 * L μ := (ZMod.val_lt (x μ)).trans_eq (doubleExtent_self L μ)
    have hxlt : (x μ).val / 2 < L μ := by omega
    have hval_coarse : (coarseSite L μ x μ).val = (x μ).val / 2 := by
      simpa [coarseSite] using ZMod.val_natCast_of_lt hxlt
    by_cases hpar : (x μ).val % 2 = 0
    · simp only [hpar, ↓reduceIte, Sum.elim_inl]
      ext α
      rcases eq_or_ne α μ with rfl | hα
      · apply ZMod.val_injective; rw [val_embedEven_self, hval_coarse]; omega
      · simp [coarseSite, hα, embedEven_apply_of_ne L hα]
    · simp only [hpar, ↓reduceIte, Sum.elim_inr]
      ext α
      rcases eq_or_ne α μ with rfl | hα
      · apply ZMod.val_injective; rw [val_embedOdd_self, hval_coarse]; omega
      · simp [coarseSite, hα, embedOdd_apply_of_ne L hα, embedEven_apply_of_ne L hα]

@[simp, grind =]
theorem siteParityEquiv_inl {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (X : TorusSite d L) : siteParityEquiv L μ (Sum.inl X) = embedEven L μ X := by rfl

@[simp, grind =]
theorem siteParityEquiv_inr {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (X : TorusSite d L) : siteParityEquiv L μ (Sum.inr X) = embedOdd L μ X := by rfl

@[simp, grind =]
theorem siteParityEquiv_symm_embedEven {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (X : TorusSite d L) : (siteParityEquiv L μ).symm (embedEven L μ X) = Sum.inl X :=
  (siteParityEquiv L μ).symm_apply_apply (Sum.inl X)

@[simp, grind =]
theorem siteParityEquiv_symm_embedOdd {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (X : TorusSite d L) : (siteParityEquiv L μ).symm (embedOdd L μ X) = Sum.inr X :=
  (siteParityEquiv L μ).symm_apply_apply (Sum.inr X)

@[simp, grind =]
theorem siteParityEquiv_symm_zero {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d) :
    (siteParityEquiv L μ).symm 0 = Sum.inl 0 := by
  rw [← embedEven_zero L μ, siteParityEquiv_symm_embedEven]

/-- Shifting an odd site $(2X + \hat\mu)$ forward along `μ` lands on the next coarse even site
$2(X + \hat\mu)$. -/
@[simp, grind =]
theorem shift_embedOdd_self {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (X : TorusSite d L) :
    shift (embedOdd L μ X) μ = embedEven L μ (shift X μ) := by
  ext α
  rcases eq_or_ne α μ with rfl | hα
  · rw [shift_apply_self, embedOdd_apply_self, embedEven_apply_self, embedEven_apply_self,
      shift_apply_self]
    have hxlt := ZMod.val_lt (X α)
    by_cases hwrap : (X α).val + 1 < L α
    · have hval1 : (X α + 1).val = (X α).val + 1 := by
        have hcast : X α + 1 = (((X α).val + 1 : ℕ) : ZMod (L α)) := by simp [Nat.cast_add]
        rw [hcast, ZMod.val_natCast_of_lt hwrap]
      rw [hval1]; push_cast; ring
    · have htop : (X α).val + 1 = L α := by omega
      have hx1 : X α + 1 = 0 := by
        have hcast : (((X α).val + 1 : ℕ) : ZMod (L α)) = 0 := by
          rw [htop]; exact ZMod.natCast_self (L α)
        simpa [Nat.cast_add] using hcast
      rw [hx1, ZMod.val_zero, mul_zero, Nat.cast_zero]
      have htop2 : 2 * (X α).val + 1 + 1 = doubleExtent L α α := by
        rw [doubleExtent_self]; omega
      have hcast2 : (((2 * (X α).val + 1 + 1 : ℕ)) : ZMod (doubleExtent L α α)) = 0 := by
        rw [htop2]; exact ZMod.natCast_self (doubleExtent L α α)
      simpa [Nat.cast_add] using hcast2
  · simp [hα, embedOdd_apply_of_ne L hα, embedEven_apply_of_ne L hα]

/-- Shifting an even site along a transverse direction `ν ≠ μ` commutes with `embedEven`. -/
@[simp, grind =]
theorem shift_embedEven_of_ne {d : ℕ} (L : Fin d → ℕ) {μ ν : Fin d} (hν : ν ≠ μ)
    (X : TorusSite d L) :
    shift (embedEven L μ X) ν = embedEven L μ (shift X ν) := by
  ext α
  rcases eq_or_ne α ν with rfl | hαν
  · rw [shift_apply_self, embedEven_apply_of_ne L hν, embedEven_apply_of_ne L hν, shift_apply_self,
      cast_zmod_add_one (doubleExtent_of_ne L hν).symm]
  · rcases eq_or_ne α μ with rfl | hαμ
    · simp [hαν, embedEven_apply_self]
    · simp [hαν, embedEven_apply_of_ne L hαμ]

/-- Shifting an odd site along a transverse direction `ν ≠ μ` commutes with `embedOdd`. -/
@[simp, grind =]
theorem shift_embedOdd_of_ne {d : ℕ} (L : Fin d → ℕ) {μ ν : Fin d} (hν : ν ≠ μ)
    (X : TorusSite d L) :
    shift (embedOdd L μ X) ν = embedOdd L μ (shift X ν) := by
  rw [embedOdd_def, shift_comm, shift_embedEven_of_ne L hν, embedOdd_def]

/-! ### Free Refinement Coordinates, Link Decimation, and Link Refinement -/

/-- The $(d-1) V_{\mathrm{c}}$ free group elements $F_\nu(X) \in G$ ($\nu \neq \mu$) generated
during a single-direction lattice refinement along `μ`. -/
abbrev RefinementFreeVars (d : ℕ) (L : Fin d → ℕ) (μ : Fin d) (G : Type*) : Type _ :=
  TorusSite d L → { ν : Fin d // ν ≠ μ } → G

private lemma card_transverseDir (d : ℕ) (μ : Fin d) :
    Fintype.card { ν : Fin d // ν ≠ μ } = d - 1 := by
  simp [Fintype.card_subtype_compl]

/-- Level count identity: a single-direction refinement along `μ` introduces exactly
$(d - 1) V_{\mathrm{c}}$ free group coordinates. -/
theorem card_refinementFreeCoords (d : ℕ) (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d) :
    Fintype.card (TorusSite d L × { ν : Fin d // ν ≠ μ }) = (d - 1) * latticeVolume d L := by
  rw [Fintype.card_prod, card_torusSite, card_transverseDir, mul_comm]

/-- Anisotropic link decimation along `μ`:
$U^{\mathrm{c}}_\mu(X) = U_\mu(2X)\, U_\mu(2X + \hat\mu)$ and
$U^{\mathrm{c}}_\nu(X) = U_\nu(2X)$ for $\nu \neq \mu$. -/
def decimateLinks {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Mul G]
    (μ : Fin d) (U : LinkField d (doubleExtent L μ) G) : LinkField d L G :=
  fun X α ↦
    if α = μ then U (embedEven L μ X) μ * U (embedOdd L μ X) μ
    else U (embedEven L μ X) α

theorem decimateLinks_def {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Mul G]
    (μ : Fin d) (U : LinkField d (doubleExtent L μ) G) (X : TorusSite d L) (α : Fin d) :
    decimateLinks μ U X α =
      if α = μ then U (embedEven L μ X) μ * U (embedOdd L μ X) μ
      else U (embedEven L μ X) α := by rfl

@[simp, grind =]
theorem decimateLinks_self {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Mul G]
    (μ : Fin d) (U : LinkField d (doubleExtent L μ) G) (X : TorusSite d L) :
    decimateLinks μ U X μ = U (embedEven L μ X) μ * U (embedOdd L μ X) μ := by
  simp [decimateLinks]

@[simp, grind =]
theorem decimateLinks_of_ne {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Mul G]
    {μ ν : Fin d} (hν : ν ≠ μ) (U : LinkField d (doubleExtent L μ) G) (X : TorusSite d L) :
    decimateLinks μ U X ν = U (embedEven L μ X) ν := by
  simp [decimateLinks, hν]

/-- Anisotropic link refinement along `μ` in the gauge $U_\mu(2X) = 1$:
$U_\mu(2X) = 1$, $U_\mu(2X + \hat\mu) = U^{\mathrm{c}}_\mu(X)$,
$U_\nu(2X) = U^{\mathrm{c}}_\nu(X)$, and
$U_\nu(2X + \hat\mu) = F_\nu(X)\, U^{\mathrm{c}}_\nu(X)$ for $\nu \neq \mu$. -/
def refineLinks {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)] {G : Type*} [Monoid G]
    (μ : Fin d) (U_c : LinkField d L G) (F : RefinementFreeVars d L μ G) :
    LinkField d (doubleExtent L μ) G :=
  fun x α ↦
    match (siteParityEquiv L μ).symm x with
    | Sum.inl X => if α = μ then 1 else U_c X α
    | Sum.inr X => if h : α = μ then U_c X μ else F X ⟨α, h⟩ * U_c X α

@[simp, grind =]
theorem refineLinks_embedEven_self {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Monoid G] (μ : Fin d) (U_c : LinkField d L G)
    (F : RefinementFreeVars d L μ G) (X : TorusSite d L) :
    refineLinks μ U_c F (embedEven L μ X) μ = 1 := by simp [refineLinks]

@[simp, grind =]
theorem refineLinks_embedEven_of_ne {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Monoid G] {μ ν : Fin d} (hν : ν ≠ μ) (U_c : LinkField d L G)
    (F : RefinementFreeVars d L μ G) (X : TorusSite d L) :
    refineLinks μ U_c F (embedEven L μ X) ν = U_c X ν := by simp [refineLinks, hν]

@[simp, grind =]
theorem refineLinks_embedOdd_self {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Monoid G] (μ : Fin d) (U_c : LinkField d L G)
    (F : RefinementFreeVars d L μ G) (X : TorusSite d L) :
    refineLinks μ U_c F (embedOdd L μ X) μ = U_c X μ := by simp [refineLinks]

@[simp, grind =]
theorem refineLinks_embedOdd_of_ne {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Monoid G] {μ ν : Fin d} (hν : ν ≠ μ) (U_c : LinkField d L G)
    (F : RefinementFreeVars d L μ G) (X : TorusSite d L) :
    refineLinks μ U_c F (embedOdd L μ X) ν = F X ⟨ν, hν⟩ * U_c X ν := by
  simp [refineLinks, hν]

/-! ### Three-Step Exactness: Bijection, Odd-Site Gauge Fixing, and Unit Haar Jacobian -/

/-- Exactness step (i), part 1: decimating a refined link field recovers the coarse link field. -/
@[simp, grind =]
theorem decimateLinks_refineLinks {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Monoid G] (μ : Fin d) (U_c : LinkField d L G)
    (F : RefinementFreeVars d L μ G) :
    decimateLinks μ (refineLinks μ U_c F) = U_c := by
  ext X α
  rcases eq_or_ne α μ with rfl | h
  · simp
  · simp [h]

/-- Exactness step (i), part 2 (Class 1 generated plaquettes): at every $\mu$-even site, the
elementary $(\mu, \nu)$ plaquette of `refineLinks μ U_c F` equals the generated element
$F_\nu(X)$. -/
@[simp, grind =]
theorem plaquette_refineLinks_even {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] {μ ν : Fin d} (hν : ν ≠ μ) (U_c : LinkField d L G)
    (F : RefinementFreeVars d L μ G) (X : TorusSite d L) :
    plaquette (refineLinks μ U_c F) (embedEven L μ X) μ ν = F X ⟨ν, hν⟩ := by
  rw [plaquette_def]
  simp [hν, mul_assoc]

/-- Fine link fields satisfying the refinement gauge condition $U_\mu(2X) = 1$ at all $\mu$-even
sites. -/
abbrev RefinementGaugeLinkField (d : ℕ) (L : Fin d → ℕ) (μ : Fin d) (G : Type*) [One G] :
    Type _ :=
  { U : LinkField d (doubleExtent L μ) G // ∀ X : TorusSite d L, U (embedEven L μ X) μ = 1 }

/-- Exactness step (i), bijection: fine link fields in the gauge $U_\mu(2X) = 1$ are in canonical
bijection with pairs $(U^{\mathrm{c}}, F)$ of coarse link fields and free refinement variables. -/
def refinementGaugeEquiv (d : ℕ) (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (G : Type*) [Group G] :
    RefinementGaugeLinkField d L μ G ≃ LinkField d L G × RefinementFreeVars d L μ G where
  toFun U := (decimateLinks μ U.1, fun X ν ↦ plaquette U.1 (embedEven L μ X) μ ν.1)
  invFun p := ⟨refineLinks μ p.1 p.2, refineLinks_embedEven_self μ p.1 p.2⟩
  left_inv := fun ⟨U, hU⟩ ↦ by
    ext x α
    rcases (siteParityEquiv L μ).surjective x with ⟨X | X, rfl⟩
    · rcases eq_or_ne α μ with rfl | hα
      · simp [hU X]
      · simp [hα]
    · rcases eq_or_ne α μ with rfl | hα
      · simp [hU X]
      · simp [plaquette_def, hα, hU X, hU (shift X α), mul_assoc]
  right_inv := fun ⟨U_c, F⟩ ↦
    Prod.ext (decimateLinks_refineLinks μ U_c F)
      (by ext X ν; exact plaquette_refineLinks_even ν.2 U_c F X)

/-- Gauge transformation supported on $\mu$-odd sites setting $g(2X) = 1$ and
$g(2X + \hat\mu) = U'_\mu(2X)$. -/
def oddSiteGauge {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)] {G : Type*} [One G]
    (μ : Fin d) (U' : LinkField d (doubleExtent L μ) G) :
    TorusSite d (doubleExtent L μ) → G :=
  fun x ↦
    match (siteParityEquiv L μ).symm x with
    | Sum.inl _ => 1
    | Sum.inr X => U' (embedEven L μ X) μ

@[simp, grind =]
theorem oddSiteGauge_embedEven {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)] {G : Type*} [One G]
    (μ : Fin d) (U' : LinkField d (doubleExtent L μ) G) (X : TorusSite d L) :
    oddSiteGauge μ U' (embedEven L μ X) = 1 := by simp [oddSiteGauge]

@[simp, grind =]
theorem oddSiteGauge_embedOdd {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)] {G : Type*} [One G]
    (μ : Fin d) (U' : LinkField d (doubleExtent L μ) G) (X : TorusSite d L) :
    oddSiteGauge μ U' (embedOdd L μ X) = U' (embedEven L μ X) μ := by simp [oddSiteGauge]

/-- Exactness step (ii)(a): applying `oddSiteGauge` brings any fine link field `U'` into the
refinement gauge $U_\mu(2X) = 1$. -/
theorem gaugeTransform_oddSiteGauge_embedEven_self {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] (μ : Fin d) (U' : LinkField d (doubleExtent L μ) G)
    (X : TorusSite d L) :
    gaugeTransform (oddSiteGauge μ U') U' (embedEven L μ X) μ = 1 := by simp

/-- Any gauge transformation equal to `1` on all $\mu$-even sites leaves every decimated link
unchanged. -/
theorem decimateLinks_gaugeTransform_of_even_eq_one {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] (μ : Fin d) {g : TorusSite d (doubleExtent L μ) → G}
    (hg : ∀ X : TorusSite d L, g (embedEven L μ X) = 1)
    (U' : LinkField d (doubleExtent L μ) G) :
    decimateLinks μ (gaugeTransform g U') = decimateLinks μ U' := by
  ext X α
  rcases eq_or_ne α μ with rfl | hα
  · simp [hg X, hg (shift X α), mul_assoc]
  · simp [hα, hg X, hg (shift X α)]

/-- Exactness step (ii)(b): `oddSiteGauge` leaves every decimated coarse link unchanged. -/
@[simp, grind =]
theorem decimateLinks_gaugeTransform_oddSiteGauge {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] (μ : Fin d) (U' : LinkField d (doubleExtent L μ) G) :
    decimateLinks μ (gaugeTransform (oddSiteGauge μ U') U') = decimateLinks μ U' :=
  decimateLinks_gaugeTransform_of_even_eq_one μ (oddSiteGauge_embedEven μ U') U'

/-- Exactness step (ii)(c): `oddSiteGauge μ U'` is the unique gauge transformation equal to `1` on
all $\mu$-even sites that enforces $U_\mu(2X) = 1$. -/
theorem eq_oddSiteGauge_of_gaugeTransform_eq_one {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] (μ : Fin d) (U' : LinkField d (doubleExtent L μ) G)
    {g : TorusSite d (doubleExtent L μ) → G}
    (heven : ∀ X : TorusSite d L, g (embedEven L μ X) = 1)
    (hgauge : ∀ X : TorusSite d L, gaugeTransform g U' (embedEven L μ X) μ = 1) :
    g = oddSiteGauge μ U' := by
  ext x
  rcases (siteParityEquiv L μ).surjective x with ⟨X | X, rfl⟩
  · simp [heven X]
  · have hX := hgauge X
    simp only [gaugeTransform_apply, heven X, one_mul, shift_embedEven_self] at hX
    exact (mul_inv_eq_one.mp hX).symm.trans (oddSiteGauge_embedOdd μ U' X).symm

/-- Every fine link field `U'` is brought into the canonical `refineLinks` form of its decimated
field `decimateLinks μ U'` by `oddSiteGauge μ U'`. -/
theorem gaugeTransform_oddSiteGauge_eq_refineLinks {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] (μ : Fin d) (U' : LinkField d (doubleExtent L μ) G) :
    gaugeTransform (oddSiteGauge μ U') U' =
      refineLinks μ (decimateLinks μ U')
        (fun X ν ↦ plaquette (gaugeTransform (oddSiteGauge μ U') U') (embedEven L μ X) μ ν.1) := by
  let hmem : RefinementGaugeLinkField d L μ G :=
    ⟨gaugeTransform (oddSiteGauge μ U') U', gaugeTransform_oddSiteGauge_embedEven_self μ U'⟩
  have hinv : refineLinks μ (decimateLinks μ (gaugeTransform (oddSiteGauge μ U') U'))
      (fun X ν ↦ plaquette (gaugeTransform (oddSiteGauge μ U') U') (embedEven L μ X) μ ν.1) =
      gaugeTransform (oddSiteGauge μ U') U' :=
    congrArg Subtype.val ((refinementGaugeEquiv d L μ G).left_inv hmem)
  rw [decimateLinks_gaugeTransform_oddSiteGauge] at hinv
  exact hinv.symm

section HaarExactness

/-- Product normalized Haar probability measure on `RefinementFreeVars d L μ G`. -/
noncomputable def freeHaarProb (d : ℕ) (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : Measure (RefinementFreeVars d L μ G) :=
  Measure.pi fun _ : TorusSite d L ↦ Measure.pi fun _ : { ν : Fin d // ν ≠ μ } ↦
    TauCeti.haarProb G

theorem freeHaarProb_def (d : ℕ) (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] :
    freeHaarProb d L μ G =
      Measure.pi fun _ : TorusSite d L ↦ Measure.pi fun _ : { ν : Fin d // ν ≠ μ } ↦
        TauCeti.haarProb G := by rfl

/-- Product normalized Haar measure `freeHaarProb d L μ G` is a probability measure. -/
instance instIsProbabilityMeasureFreeHaarProb (d : ℕ) (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (freeHaarProb d L μ G) := by
  rw [freeHaarProb_def]; infer_instance

private lemma measurePreserving_uncurryProd {α β γ : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace γ] (μ₀ : Measure γ) [SigmaFinite μ₀] :
    MeasurePreserving (fun (f : α → β → γ) (p : α × β) ↦ f p.1 p.2)
      (Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ μ₀)
      (Measure.pi fun _ : α × β ↦ μ₀) := by
  have hcurry := (TauCeti.measurePreserving_piCurry (fun (_ : α) (_ : β) ↦ μ₀)).symm
    (MeasurableEquiv.piCurry fun (_ : α) (_ : β) ↦ γ)
  have hcongr := measurePreserving_piCongrLeft (fun _ : α × β ↦ μ₀) (Equiv.sigmaEquivProd α β)
  convert hcongr.comp hcurry using 1
  ext f ⟨a, b⟩
  simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    MeasurableEquiv.coe_piCurry_symm]
  rfl

/-- Exactness step (iii)(a), curried fiber form: for any fixed coarse link field `U_c`, mapping
`F` to the $\mu$-odd transverse links `refineLinks μ U_c F (embedOdd L μ X) ν.1` preserves
`freeHaarProb`. -/
theorem measurePreserving_refineLinks_oddFiber {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Fin d) (U_c : LinkField d L G) :
    MeasurePreserving
      (fun (F : RefinementFreeVars d L μ G) X (ν : { ν : Fin d // ν ≠ μ }) ↦
        refineLinks μ U_c F (embedOdd L μ X) ν.1)
      (freeHaarProb d L μ G) (freeHaarProb d L μ G) := by
  have hfun : (fun (F : RefinementFreeVars d L μ G) X (ν : { ν : Fin d // ν ≠ μ }) ↦
      refineLinks μ U_c F (embedOdd L μ X) ν.1) =
      fun F X ν ↦ F X ν * U_c X ν.1 := by
    ext F X ν; exact refineLinks_embedOdd_of_ne ν.2 U_c F X
  rw [hfun, freeHaarProb_def]
  exact measurePreserving_pi
    (fun _ : TorusSite d L ↦ Measure.pi fun _ : { ν : Fin d // ν ≠ μ } ↦ TauCeti.haarProb G)
    (fun _ : TorusSite d L ↦ Measure.pi fun _ : { ν : Fin d // ν ≠ μ } ↦ TauCeti.haarProb G)
    (f := fun X (u : { ν : Fin d // ν ≠ μ } → G) ν ↦ u ν * U_c X ν.1) fun X ↦
    measurePreserving_pi
      (fun _ : { ν : Fin d // ν ≠ μ } ↦ TauCeti.haarProb G)
      (fun _ : { ν : Fin d // ν ≠ μ } ↦ TauCeti.haarProb G)
      (f := fun ν (v : G) ↦ v * U_c X ν.1) fun ν ↦
      measurePreserving_mul_right (TauCeti.haarProb G) (U_c X ν.1)

/-- Exactness step (iii)(a), uncurried coordinate form: for fixed `U_c`, mapping `F` to
`fun (X, ν) ↦ refineLinks μ U_c F (embedOdd L μ X) ν.1` preserves product Haar measure. -/
theorem measurePreserving_refineLinks_oddFiber_uncurried {d : ℕ} {L : Fin d → ℕ}
    [∀ α, NeZero (L α)] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Fin d) (U_c : LinkField d L G) :
    MeasurePreserving
      (fun (F : RefinementFreeVars d L μ G) (p : TorusSite d L × { ν : Fin d // ν ≠ μ }) ↦
        refineLinks μ U_c F (embedOdd L μ p.1) p.2.1)
      (freeHaarProb d L μ G)
      (Measure.pi fun _ : TorusSite d L × { ν : Fin d // ν ≠ μ } ↦ TauCeti.haarProb G) := by
  have h1 : MeasurePreserving
      (fun (F : RefinementFreeVars d L μ G) (p : TorusSite d L × { ν : Fin d // ν ≠ μ }) ↦
        F p.1 p.2)
      (freeHaarProb d L μ G)
      (Measure.pi fun _ : TorusSite d L × { ν : Fin d // ν ≠ μ } ↦ TauCeti.haarProb G) := by
    rw [freeHaarProb_def]; exact measurePreserving_uncurryProd (TauCeti.haarProb G)
  exact h1.comp (measurePreserving_refineLinks_oddFiber μ U_c)

/-- Index type of non-fixed fine links under refinement along `μ` (all fine links except the
gauge-fixed links `(embedEven L μ X, μ)`). -/
abbrev NonFixedFineLink (d : ℕ) (L : Fin d → ℕ) (μ : Fin d) : Type :=
  { p : TorusSite d (doubleExtent L μ) × Fin d //
      ¬ (p.2 = μ ∧ ∃ X : TorusSite d L, p.1 = embedEven L μ X) }

/-- Product normalized Haar probability measure on `NonFixedFineLink d L μ → G`. -/
noncomputable def nonFixedLinkHaarProb (d : ℕ) (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : Measure (NonFixedFineLink d L μ → G) :=
  Measure.pi fun _ : NonFixedFineLink d L μ ↦ TauCeti.haarProb G

theorem nonFixedLinkHaarProb_def (d : ℕ) (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] :
    nonFixedLinkHaarProb d L μ G =
      Measure.pi fun _ : NonFixedFineLink d L μ ↦ TauCeti.haarProb G := by rfl

/-- Explicit index bijection partitioning `NonFixedFineLink d L μ` into coarse-inherited links and
newly generated $\mu$-odd transverse links. -/
def nonFixedLinkIndexEquiv {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d) :
    (TorusSite d L × Fin d) ⊕ (TorusSite d L × { ν : Fin d // ν ≠ μ }) ≃
      NonFixedFineLink d L μ where
  toFun s := match s with
    | Sum.inl (X, α) =>
      if h : α = μ then
        ⟨(embedOdd L μ X, μ), fun ⟨_, Y, hY⟩ ↦ embedEven_ne_embedOdd L μ Y X hY.symm⟩
      else
        ⟨(embedEven L μ X, α), fun ⟨hμ, _⟩ ↦ h hμ⟩
    | Sum.inr (X, ν) =>
      ⟨(embedOdd L μ X, ν.1), fun ⟨_, Y, hY⟩ ↦ embedEven_ne_embedOdd L μ Y X hY.symm⟩
  invFun q :=
    match (siteParityEquiv L μ).symm q.1.1 with
    | Sum.inl X => Sum.inl (X, q.1.2)
    | Sum.inr X =>
      if hα : q.1.2 = μ then Sum.inl (X, μ)
      else Sum.inr (X, ⟨q.1.2, hα⟩)
  left_inv s := by
    rcases s with ⟨X, α⟩ | ⟨X, ν⟩
    · rcases eq_or_ne α μ with rfl | h
      · simp
      · simp [h]
    · simp [ν.2]
  right_inv := fun ⟨⟨x, α⟩, hnf⟩ ↦ by
    rcases (siteParityEquiv L μ).surjective x with ⟨X | X, rfl⟩
    · have hα : α ≠ μ := fun hμ ↦ hnf ⟨hμ, X, rfl⟩
      simp [hα]
    · rcases eq_or_ne α μ with rfl | hα
      · simp
      · simp [hα]

/-- Exactness step (iii)(b), joint unit Haar Jacobian: mapping `(U_c, F)` to the non-fixed links
of `refineLinks μ U_c F` is `MeasurePreserving` from
`(linkHaarProb d L G).prod (freeHaarProb d L μ G)` to `nonFixedLinkHaarProb d L μ G`. -/
theorem measurePreserving_refineNonFixedLinks (d : ℕ) (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] :
    MeasurePreserving
      (fun (p : LinkField d L G × RefinementFreeVars d L μ G) (q : NonFixedFineLink d L μ) ↦
        refineLinks μ p.1 p.2 q.1.1 q.1.2)
      ((linkHaarProb d L G).prod (freeHaarProb d L μ G))
      (nonFixedLinkHaarProb d L μ G) := by
  let gSkew : LinkField d L G → RefinementFreeVars d L μ G → RefinementFreeVars d L μ G :=
    fun U_c F X ν ↦ F X ν * U_c X ν.1
  have hgMeas : Measurable (Function.uncurry gSkew) := by
    rw [measurable_pi_iff]; intro X
    rw [measurable_pi_iff]; intro ν
    have h1 : Measurable fun p : LinkField d L G × RefinementFreeVars d L μ G ↦ p.2 X ν :=
      (measurable_pi_apply ν).comp ((measurable_pi_apply X).comp measurable_snd)
    have h2 : Measurable fun p : LinkField d L G × RefinementFreeVars d L μ G ↦ p.1 X ν.1 :=
      (measurable_pi_apply ν.1).comp ((measurable_pi_apply X).comp measurable_fst)
    exact Measurable.mul h1 h2
  have hskew : MeasurePreserving (fun p : LinkField d L G × RefinementFreeVars d L μ G ↦
      (p.1, gSkew p.1 p.2))
      ((linkHaarProb d L G).prod (freeHaarProb d L μ G))
      ((linkHaarProb d L G).prod (freeHaarProb d L μ G)) :=
    (MeasurePreserving.id (linkHaarProb d L G)).skew_product hgMeas
      (Filter.Eventually.of_forall fun U_c ↦ by
        have hfun : gSkew U_c = fun F X ν ↦ refineLinks μ U_c F (embedOdd L μ X) ν.1 := by
          ext F X ν; exact (refineLinks_embedOdd_of_ne ν.2 U_c F X).symm
        rw [hfun]
        exact (measurePreserving_refineLinks_oddFiber μ U_c).map_eq)
  have hprod : MeasurePreserving
      (Prod.map
        (fun (U : LinkField d L G) (p : TorusSite d L × Fin d) ↦ U p.1 p.2)
        (fun (F : RefinementFreeVars d L μ G) (p : TorusSite d L × { ν : Fin d // ν ≠ μ }) ↦
          F p.1 p.2))
      ((linkHaarProb d L G).prod (freeHaarProb d L μ G))
      ((Measure.pi fun _ : TorusSite d L × Fin d ↦ TauCeti.haarProb G).prod
        (Measure.pi fun _ : TorusSite d L × { ν : Fin d // ν ≠ μ } ↦ TauCeti.haarProb G)) := by
    rw [linkHaarProb_def, freeHaarProb_def]
    exact (measurePreserving_uncurryProd (TauCeti.haarProb G)).prod
      (measurePreserving_uncurryProd (TauCeti.haarProb G))
  have hsum := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : (TorusSite d L × Fin d) ⊕ (TorusSite d L × { ν : Fin d // ν ≠ μ }) ↦
      TauCeti.haarProb G)
  let eIdx := (nonFixedLinkIndexEquiv L μ).symm
  have hidx := (measurePreserving_piCongrLeft
    (fun _ : (TorusSite d L × Fin d) ⊕ (TorusSite d L × { ν : Fin d // ν ≠ μ }) ↦
      TauCeti.haarProb G) eIdx).symm
    (MeasurableEquiv.piCongrLeft
      (fun _ : (TorusSite d L × Fin d) ⊕ (TorusSite d L × { ν : Fin d // ν ≠ μ }) ↦ G) eIdx)
  rw [nonFixedLinkHaarProb_def]
  convert ((hidx.comp hsum).comp hprod).comp hskew using 1
  ext ⟨U_c, F⟩ ⟨⟨x, α⟩, hnf⟩
  have hidx_apply : ∀ (g : (TorusSite d L × Fin d) ⊕ (TorusSite d L × { ν : Fin d // ν ≠ μ }) → G),
      (MeasurableEquiv.piCongrLeft
        (fun _ : (TorusSite d L × Fin d) ⊕ (TorusSite d L × { ν : Fin d // ν ≠ μ }) ↦ G)
        eIdx).symm g ⟨(x, α), hnf⟩ = g (eIdx ⟨(x, α), hnf⟩) := fun _ ↦ rfl
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, hidx_apply]
  rcases (siteParityEquiv L μ).surjective x with ⟨X | X, rfl⟩
  · have hα : α ≠ μ := fun hμ ↦ hnf ⟨hμ, X, rfl⟩
    simp [eIdx, nonFixedLinkIndexEquiv, hα, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.sumPiEquivProdPi_symm_apply]
  · rcases eq_or_ne α μ with rfl | hα
    · simp [eIdx, nonFixedLinkIndexEquiv, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
        Equiv.sumPiEquivProdPi_symm_apply]
    · simp [eIdx, nonFixedLinkIndexEquiv, hα, gSkew, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
        Equiv.sumPiEquivProdPi_symm_apply]

end HaarExactness

/-! ### Plaquette Blocking, Four-Class Plaquette Completion, and Holonomy Preservation -/

/-- Plaquette blocking in the gauge $U_\mu(2X) = 1$: the coarse $(\mu, \nu)$ plaquette of
`decimateLinks μ U` equals the ordered product $P_{\mu\nu}(2X + \hat\mu)\, P_{\mu\nu}(2X)$. -/
theorem plaquette_decimateLinks_self_left {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] {μ ν : Fin d} (hν : ν ≠ μ)
    (U : LinkField d (doubleExtent L μ) G)
    (hU : ∀ Y : TorusSite d L, U (embedEven L μ Y) μ = 1) (X : TorusSite d L) :
    plaquette (decimateLinks μ U) X μ ν =
      plaquette U (embedOdd L μ X) μ ν * plaquette U (embedEven L μ X) μ ν := by
  simp only [plaquette_def, decimateLinks_self, decimateLinks_of_ne hν, hU X, hU (shift X ν),
    shift_embedEven_self, shift_embedOdd_self, shift_embedEven_of_ne L hν,
    shift_embedOdd_of_ne L hν]
  group

/-- Plaquette blocking on transverse planes $(\nu, \rho)$ with $\nu, \rho \neq \mu$: the coarse
plaquette of `decimateLinks μ U` equals the fine plaquette at the $\mu$-even site $2X$. -/
@[simp, grind =]
theorem plaquette_decimateLinks_transverse {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    {μ ν ρ : Fin d} (hν : ν ≠ μ) (hρ : ρ ≠ μ)
    (U : LinkField d (doubleExtent L μ) G) (X : TorusSite d L) :
    plaquette (decimateLinks μ U) X ν ρ = plaquette U (embedEven L μ X) ν ρ := by
  rw [plaquette_def, plaquette_def]
  simp [hν, hρ]

/-- Class 2 plaquette completion (blocking partner): for $\nu \neq \mu$,
$P_{\mu\nu}(2X + \hat\mu) = P^{\mathrm{c}}_{\mu\nu}(X)\, F_\nu(X)^{-1}$. -/
@[simp, grind =]
theorem plaquette_refineLinks_odd_partner {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] {μ ν : Fin d} (hν : ν ≠ μ) (U_c : LinkField d L G)
    (F : RefinementFreeVars d L μ G) (X : TorusSite d L) :
    plaquette (refineLinks μ U_c F) (embedOdd L μ X) μ ν =
      plaquette U_c X μ ν * (F X ⟨ν, hν⟩)⁻¹ := by
  rw [plaquette_def, plaquette_def]
  simp [hν, mul_assoc]

/-- Blocking relation for `refineLinks`: the product of the odd and even fine $(\mu, \nu)$
plaquettes reproduces the coarse plaquette $P^{\mathrm{c}}_{\mu\nu}(X)$ exactly. -/
theorem plaquette_refineLinks_mul_even {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] {μ ν : Fin d} (hν : ν ≠ μ) (U_c : LinkField d L G)
    (F : RefinementFreeVars d L μ G) (X : TorusSite d L) :
    plaquette (refineLinks μ U_c F) (embedOdd L μ X) μ ν *
        plaquette (refineLinks μ U_c F) (embedEven L μ X) μ ν =
      plaquette U_c X μ ν := by
  rw [plaquette_refineLinks_odd_partner hν, plaquette_refineLinks_even hν]
  group

/-- Class 3 plaquette completion (copied transverse plaquette): for $\nu, \rho \neq \mu$,
$P_{\nu\rho}(2X) = P^{\mathrm{c}}_{\nu\rho}(X)$. -/
@[simp, grind =]
theorem plaquette_refineLinks_even_transverse {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] {μ ν ρ : Fin d} (hν : ν ≠ μ) (hρ : ρ ≠ μ) (U_c : LinkField d L G)
    (F : RefinementFreeVars d L μ G) (X : TorusSite d L) :
    plaquette (refineLinks μ U_c F) (embedEven L μ X) ν ρ = plaquette U_c X ν ρ := by
  rw [plaquette_def, plaquette_def]
  simp [hν, hρ]

/-- Class 4 plaquette completion (cube-determined transverse plaquette): for $\nu, \rho \neq \mu$,
$P_{\nu\rho}(2X + \hat\mu) = F_\nu(X)\, T_\nu[F_\rho(X + \hat\nu)]\, P^{\mathrm{c}}_{\nu\rho}(X)\,
T_\rho[F_\nu(X + \hat\rho)]^{-1}\, F_\rho(X)^{-1}$. -/
theorem plaquette_refineLinks_odd_transverse {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] {μ ν ρ : Fin d} (hν : ν ≠ μ) (hρ : ρ ≠ μ) (U_c : LinkField d L G)
    (F : RefinementFreeVars d L μ G) (X : TorusSite d L) :
    plaquette (refineLinks μ U_c F) (embedOdd L μ X) ν ρ =
      F X ⟨ν, hν⟩ * parallelTransport U_c X ν (F (shift X ν) ⟨ρ, hρ⟩) *
        plaquette U_c X ν ρ *
        (parallelTransport U_c X ρ (F (shift X ρ) ⟨ν, hν⟩))⁻¹ * (F X ⟨ρ, hρ⟩)⁻¹ := by
  simp only [plaquette_def, parallelTransport_def, shift_embedOdd_of_ne L hν,
    shift_embedOdd_of_ne L hρ, refineLinks_embedOdd_of_ne hν, refineLinks_embedOdd_of_ne hρ]
  group

private lemma shiftNat_embedEven_of_ne {d : ℕ} (L : Fin d → ℕ) {μ ν : Fin d} (hν : ν ≠ μ)
    (X : TorusSite d L) :
    ∀ k : ℕ, shiftNat (embedEven L μ X) ν k = embedEven L μ (shiftNat X ν k)
  | 0 => by simp
  | k + 1 => by rw [shiftNat_succ, shiftNat_embedEven_of_ne L hν X k,
      shift_embedEven_of_ne L hν, shiftNat_succ]

private lemma shiftNat_embedEven_self_even_odd {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (X : TorusSite d L) :
    ∀ k : ℕ,
      shiftNat (embedEven L μ X) μ (2 * k) = embedEven L μ (shiftNat X μ k) ∧
        shiftNat (embedEven L μ X) μ (2 * k + 1) = embedOdd L μ (shiftNat X μ k)
  | 0 => by simp
  | k + 1 => by
    rcases shiftNat_embedEven_self_even_odd L μ X k with ⟨heven, hodd⟩
    have hstep1 : shiftNat (embedEven L μ X) μ (2 * (k + 1)) =
        embedEven L μ (shiftNat X μ (k + 1)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, shiftNat_succ, hodd,
        shift_embedOdd_self, shiftNat_succ]
    exact ⟨hstep1, by rw [shiftNat_succ, hstep1, shift_embedEven_self]⟩

/-- Link decimation preserves wrapping Polyakov holonomies along every lattice direction. -/
theorem holonomy_decimateLinks {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Monoid G] (μ : Fin d) (U : LinkField d (doubleExtent L μ) G)
    (X : TorusSite d L) (α : Fin d) :
    holonomy (decimateLinks μ U) X α = holonomy U (embedEven L μ X) α := by
  rcases eq_or_ne α μ with rfl | hα
  · have hprod : ∀ k : ℕ, lineProduct (decimateLinks α U) X α k =
        lineProduct U (embedEven L α X) α (2 * k) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rcases shiftNat_embedEven_self_even_odd L α X k with ⟨heven, hodd⟩
        rw [lineProduct_succ, ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          lineProduct_succ, lineProduct_succ, heven, hodd, decimateLinks_self, mul_assoc]
    rw [holonomy_def, holonomy_def, doubleExtent_self, hprod]
  · have hprod : ∀ k : ℕ, lineProduct (decimateLinks μ U) X α k =
        lineProduct U (embedEven L μ X) α k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [lineProduct_succ, lineProduct_succ, ih, shiftNat_embedEven_of_ne L hα,
          decimateLinks_of_ne hα]
    rw [holonomy_def, holonomy_def, doubleExtent_of_ne L hα, hprod]

/-- Link refinement preserves wrapping Polyakov holonomies at every $\mu$-even base site. -/
@[simp, grind =]
theorem holonomy_refineLinks_embedEven {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Monoid G] (μ : Fin d) (U_c : LinkField d L G)
    (F : RefinementFreeVars d L μ G) (X : TorusSite d L) (α : Fin d) :
    holonomy (refineLinks μ U_c F) (embedEven L μ X) α = holonomy U_c X α := by
  rw [← holonomy_decimateLinks μ (refineLinks μ U_c F) X α, decimateLinks_refineLinks]

/-! ### Multilevel Chain, Maximal Spanning-Tree Gauge Fixing, and Telescopic DOF Count -/

/-- Canonical embedding of coarse oriented links into fine links preserving fixed-link values
under `refineLinks`: $(X, \mu) \mapsto (2X + \hat\mu, \mu)$ and $(X, \nu) \mapsto (2X, \nu)$ for
$\nu \neq \mu$. -/
def embedCoarseLink {d : ℕ} (L : Fin d → ℕ) (μ : Fin d)
    (e : TorusSite d L × Fin d) : TorusSite d (doubleExtent L μ) × Fin d :=
  if e.2 = μ then (embedOdd L μ e.1, μ) else (embedEven L μ e.1, e.2)

theorem embedCoarseLink_injective {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d) :
    Function.Injective (embedCoarseLink L μ) := by
  rintro ⟨X, α⟩ ⟨Y, β⟩ h
  by_cases hα : α = μ <;> by_cases hβ : β = μ
  · have h1 : embedOdd L μ X = embedOdd L μ Y := by
      simpa [embedCoarseLink, hα, hβ] using congrArg Prod.fst h
    exact Prod.ext (embedOdd_injective L μ h1) (hα.trans hβ.symm)
  · have h2 : μ = β := by simpa [embedCoarseLink, hα, hβ] using congrArg Prod.snd h
    exact absurd h2.symm hβ
  · have h2 : α = μ := by simpa [embedCoarseLink, hα, hβ] using congrArg Prod.snd h
    exact absurd h2 hα
  · have h1 : embedEven L μ X = embedEven L μ Y := by
      simpa [embedCoarseLink, hα, hβ] using congrArg Prod.fst h
    have h2 : α = β := by simpa [embedCoarseLink, hα, hβ] using congrArg Prod.snd h
    exact Prod.ext (embedEven_injective L μ h1) h2

/-- Refined set of gauge-fixed links obtained from a coarse fixed-link set `T_c` by adjoining all
$V_{\mathrm{c}}$ even links $(2X, \mu)$ to the embedded coarse links. -/
def refineFixedLinks {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (T_c : Finset (TorusSite d L × Fin d)) :
    Finset (TorusSite d (doubleExtent L μ) × Fin d) :=
  (Finset.univ.image fun X : TorusSite d L ↦ (embedEven L μ X, μ)) ∪
    T_c.image (embedCoarseLink L μ)

/-- Exact cardinality increase of `refineFixedLinks` by $V_{\mathrm{c}}$. -/
theorem card_refineFixedLinks {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (T_c : Finset (TorusSite d L × Fin d)) :
    (refineFixedLinks L μ T_c).card = latticeVolume d L + T_c.card := by
  rw [refineFixedLinks, Finset.card_union_of_disjoint]
  · have hinj1 : Function.Injective (fun X : TorusSite d L ↦ (embedEven L μ X, μ)) :=
      fun X Y h ↦ embedEven_injective L μ (Prod.mk.inj h).1
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_univ, card_torusSite,
      Finset.card_image_of_injective _ (embedCoarseLink_injective L μ)]
  · rw [Finset.disjoint_left]
    rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨X, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨Y, α⟩, _, hY⟩
    rcases eq_or_ne α μ with rfl | hα
    · have h1' : embedOdd L α Y = embedEven L α X := by
        simpa [embedCoarseLink] using congrArg Prod.fst hY
      exact embedEven_ne_embedOdd L α X Y h1'.symm
    · have h2' : α = μ := by simpa [embedCoarseLink, hα] using congrArg Prod.snd hY
      exact hα h2'

/-- Inductive spanning-tree cardinality: if `T_c` has $V_{\mathrm{c}} - 1$ links, then
`refineFixedLinks L μ T_c` has $V_{\mathrm{f}} - 1$ links. -/
theorem card_refineFixedLinks_of_spanning {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) {T_c : Finset (TorusSite d L × Fin d)}
    (hcard : T_c.card = latticeVolume d L - 1) :
    (refineFixedLinks L μ T_c).card = latticeVolume d (doubleExtent L μ) - 1 := by
  have hpos := latticeVolume_pos d L
  rw [card_refineFixedLinks, hcard, latticeVolume_doubleExtent]
  omega

/-- On the unit $1^d$ torus, the empty fixed-link set has cardinality $V - 1 = 0$. -/
theorem card_empty_unitTorus (d : ℕ) :
    (∅ : Finset (TorusSite d (fun _ ↦ 1) × Fin d)).card =
      latticeVolume d (fun _ ↦ 1) - 1 := by
  rw [Finset.card_empty, latticeVolume_def]; simp

/-- If a coarse link field `U_c` equals `1` on `T_c`, then `refineLinks μ U_c F` equals `1` on
all of `refineFixedLinks L μ T_c`. -/
theorem refineLinks_eq_one_of_mem_refineFixedLinks {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Monoid G] (μ : Fin d) {U_c : LinkField d L G}
    (F : RefinementFreeVars d L μ G) {T_c : Finset (TorusSite d L × Fin d)}
    (hU : ∀ e ∈ T_c, U_c e.1 e.2 = 1) :
    ∀ e ∈ refineFixedLinks L μ T_c, refineLinks μ U_c F e.1 e.2 = 1 := by
  intro e he
  rcases Finset.mem_union.mp he with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨X, _, rfl⟩; simp
  · rcases Finset.mem_image.mp h2 with ⟨⟨X, α⟩, hmem, rfl⟩
    rcases eq_or_ne α μ with rfl | hα
    · simpa [embedCoarseLink] using hU (X, α) hmem
    · simpa [embedCoarseLink, hα] using hU (X, α) hmem

/-- A link subset `T` admits unique rooted tree-gauge fixing for group `G` if every link field
`U : LinkField d L G` admits a unique gauge transformation `g` with `g 0 = 1` setting all links in
`T` to `1` (meaning `T` contains no loops and spans all sites). -/
def IsTreeGaugeFixable {d : ℕ} (L : Fin d → ℕ) (G : Type*) [Group G]
    (T : Finset (TorusSite d L × Fin d)) : Prop :=
  ∀ U : LinkField d L G,
    ∃! g : TorusSite d L → G, g 0 = 1 ∧ ∀ e ∈ T, gaugeTransform g U e.1 e.2 = 1

/-- Base case of the refinement chain: on the $1^d$ one-site torus, the empty set of fixed links
is uniquely tree-gauge fixable. -/
theorem isTreeGaugeFixable_unitTorus (d : ℕ) (G : Type*) [Group G] :
    IsTreeGaugeFixable (fun _ : Fin d ↦ 1) G ∅ := by
  intro U
  refine ⟨fun _ ↦ 1, ⟨rfl, by simp⟩, ?_⟩
  rintro g ⟨hg0, _⟩
  ext x
  have hx : x = 0 := by ext α; exact Subsingleton.elim _ _
  rw [hx, hg0]

/-- Inductive step of the refinement chain: `refineFixedLinks L μ T_c` is uniquely tree-gauge
fixable (and loop-free) if and only if the coarse link set `T_c` is uniquely tree-gauge fixable. -/
theorem isTreeGaugeFixable_refineFixedLinks {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (G : Type*) [Group G] (T_c : Finset (TorusSite d L × Fin d)) :
    IsTreeGaugeFixable L G T_c ↔
      IsTreeGaugeFixable (doubleExtent L μ) G (refineFixedLinks L μ T_c) := by
  have key : ∀ (U' : LinkField d (doubleExtent L μ) G) (g : TorusSite d (doubleExtent L μ) → G),
      (g 0 = 1 ∧ ∀ e ∈ refineFixedLinks L μ T_c, gaugeTransform g U' e.1 e.2 = 1) ↔
        ((∀ X : TorusSite d L, g (embedOdd L μ X) = g (embedEven L μ X) * U' (embedEven L μ X) μ) ∧
          g 0 = 1 ∧
          ∀ e ∈ T_c,
            gaugeTransform (fun X ↦ g (embedEven L μ X)) (decimateLinks μ U') e.1 e.2 = 1) := by
    intro U' g
    constructor
    · rintro ⟨hg0, hall⟩
      have hodd : ∀ X : TorusSite d L,
          g (embedOdd L μ X) = g (embedEven L μ X) * U' (embedEven L μ X) μ := by
        intro X
        have hmem : (embedEven L μ X, μ) ∈ refineFixedLinks L μ T_c :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ X))
        have hX := hall _ hmem
        simp only [gaugeTransform_apply, shift_embedEven_self] at hX
        exact (mul_inv_eq_one.mp hX).symm
      refine ⟨hodd, hg0, fun ⟨X, α⟩ he ↦ ?_⟩
      have hmem : embedCoarseLink L μ (X, α) ∈ refineFixedLinks L μ T_c :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
      have hcoarse := hall _ hmem
      rcases eq_or_ne α μ with rfl | hα
      · simpa [embedCoarseLink, hodd X, mul_assoc] using hcoarse
      · simpa [embedCoarseLink, hα] using hcoarse
    · rintro ⟨hodd, hg0, hcoarse⟩
      refine ⟨hg0, fun e he ↦ ?_⟩
      rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨X, _, rfl⟩; simp [hodd X]
      · rcases Finset.mem_image.mp h2 with ⟨⟨X, α⟩, hmem, rfl⟩
        have hc := hcoarse (X, α) hmem
        rcases eq_or_ne α μ with rfl | hα
        · simpa [embedCoarseLink, hodd X, mul_assoc] using hc
        · simpa [embedCoarseLink, hα] using hc
  constructor
  · intro hTc U'
    rcases hTc (decimateLinks μ U') with ⟨g_c, ⟨hgc0, hgcT⟩, hgcUniq⟩
    let g : TorusSite d (doubleExtent L μ) → G := fun x ↦
      match (siteParityEquiv L μ).symm x with
      | Sum.inl X => g_c X
      | Sum.inr X => g_c X * U' (embedEven L μ X) μ
    refine ⟨g, (key U' g).mpr ⟨fun X ↦ by simp [g], by simp [g, hgc0], by simpa [g] using hgcT⟩, ?_⟩
    intro g' hg'
    rcases (key U' g').mp hg' with ⟨hodd', hg0', hcoarse'⟩
    have heq_c : (fun X ↦ g' (embedEven L μ X)) = g_c :=
      hgcUniq _ ⟨by simpa using hg0', hcoarse'⟩
    ext x
    rcases (siteParityEquiv L μ).surjective x with ⟨X | X, rfl⟩
    · simpa [g] using congrFun heq_c X
    · simp [g, hodd' X, congrFun heq_c X]
  · intro hTf U_c
    let U' : LinkField d (doubleExtent L μ) G := refineLinks μ U_c (fun _ _ ↦ 1)
    rcases hTf U' with ⟨g, hg, hgUniq⟩
    rcases (key U' g).mp hg with ⟨_, hg0, hcoarse⟩
    rw [decimateLinks_refineLinks] at hcoarse
    refine ⟨fun X ↦ g (embedEven L μ X), ⟨by simpa using hg0, hcoarse⟩, ?_⟩
    rintro g_c' ⟨hgc0', hgcT'⟩
    let g' : TorusSite d (doubleExtent L μ) → G := fun x ↦
      match (siteParityEquiv L μ).symm x with
      | Sum.inl X => g_c' X
      | Sum.inr X => g_c' X
    have hg' : g' 0 = 1 ∧ ∀ e ∈ refineFixedLinks L μ T_c, gaugeTransform g' U' e.1 e.2 = 1 :=
      (key U' g').mpr ⟨fun X ↦ by simp [g', U'], by simp [g', hgc0'],
        by simpa [g', U'] using hgcT'⟩
    have heq := hgUniq g' hg'
    ext X
    simpa [g'] using congrFun heq (embedEven L μ X)

/-- Telescopic chain degree-of-freedom count across `n` successive single-direction doublings
starting from the $1^d$ torus: $d + \sum_{i=0}^{n-1} (d - 1) 2^i = d + (d - 1)(2^n - 1)$. -/
theorem treeChainFreeVarSum (d n : ℕ) :
    d + ∑ i ∈ Finset.range n, (d - 1) * 2 ^ i = d + (d - 1) * (2 ^ n - 1) := by
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Finset.sum_range_succ, ih, ← mul_add]
    congr 1; omega

/-- For $1 \le d$, the cumulative count of holonomies plus free refinement variables equals the
exact tree-gauge link count $d \cdot 2^n - (2^n - 1)$ on a torus of volume $V = 2^n$. -/
theorem treeChainFreeVarSum_eq_nonTreeLinks {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    d + ∑ i ∈ Finset.range n, (d - 1) * 2 ^ i = d * 2 ^ n - (2 ^ n - 1) := by
  rw [treeChainFreeVarSum]
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hle : 2 ^ n - 1 ≤ d * 2 ^ n :=
    Nat.le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_left _ hd)
  zify [hd, hpow, hle]
  ring

/-! ### $U(1)$ Plaquette-Angle Blocking, Coboundary Intertwining, and Flux Inheritance -/

/-- Linear plaquette-angle blocking operator $\mathcal{M}_{\mathrm{K}}$ along direction `μ`:
sums the even and odd fine faces when `μ` lies in the face plane, and restricts to the $\mu$-even
slice on transverse planes. -/
def angleBlockMap (d : ℕ) (L : Fin d → ℕ) (μ : Fin d) :
    (TorusSite d (doubleExtent L μ) → FaceIdx d → ℝ) →ₗ[ℝ] (TorusSite d L → FaceIdx d → ℝ) where
  toFun φ X f :=
    if f.1.1 = μ ∨ f.1.2 = μ then φ (embedEven L μ X) f + φ (embedOdd L μ X) f
    else φ (embedEven L μ X) f
  map_add' φ ψ := by
    ext X f; by_cases h : f.1.1 = μ ∨ f.1.2 = μ <;> simp [h, add_add_add_comm]
  map_smul' r φ := by
    ext X f; by_cases h : f.1.1 = μ ∨ f.1.2 = μ <;> simp [h, mul_add]

@[simp, grind =]
theorem angleBlockMap_apply_of_mem {d : ℕ} {L : Fin d → ℕ} {μ : Fin d}
    (φ : TorusSite d (doubleExtent L μ) → FaceIdx d → ℝ) (X : TorusSite d L)
    {f : FaceIdx d} (hf : f.1.1 = μ ∨ f.1.2 = μ) :
    angleBlockMap d L μ φ X f = φ (embedEven L μ X) f + φ (embedOdd L μ X) f := by
  simp [angleBlockMap, hf]

@[simp, grind =]
theorem angleBlockMap_apply_of_not_mem {d : ℕ} {L : Fin d → ℕ} {μ : Fin d}
    (φ : TorusSite d (doubleExtent L μ) → FaceIdx d → ℝ) (X : TorusSite d L)
    {f : FaceIdx d} (h1 : f.1.1 ≠ μ) (h2 : f.1.2 ≠ μ) :
    angleBlockMap d L μ φ X f = φ (embedEven L μ X) f := by
  simp [angleBlockMap, h1, h2]

/-- Plaquette-angle blocking is the exact plaquette-space image of additive link-angle
decimation. -/
theorem angleBlockMap_plaquetteAngle {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (θ : TorusSite d (doubleExtent L μ) → Fin d → ℝ) (X : TorusSite d L) (f : FaceIdx d) :
    angleBlockMap d L μ (fun x g ↦ plaquetteAngle θ x g.1.1 g.1.2) X f =
      plaquetteAngle
        (fun Y α ↦ if α = μ then θ (embedEven L μ Y) μ + θ (embedOdd L μ Y) μ
          else θ (embedEven L μ Y) α)
        X f.1.1 f.1.2 := by
  rcases f with ⟨⟨α, β⟩, hαβ⟩
  have hne : α ≠ β := ne_of_lt hαβ
  rcases eq_or_ne α μ with rfl | hα
  · have hβ : β ≠ α := hne.symm
    simp only [angleBlockMap, true_or, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
      plaquetteAngle_def, shift_embedEven_self, shift_embedOdd_self,
      shift_embedEven_of_ne L hβ, shift_embedOdd_of_ne L hβ, hβ]
    ring
  · rcases eq_or_ne β μ with rfl | hβ
    · simp only [angleBlockMap, or_true, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
        plaquetteAngle_def, shift_embedEven_self, shift_embedOdd_self,
        shift_embedEven_of_ne L hα, shift_embedOdd_of_ne L hα, hα]
      ring
    · simp [angleBlockMap, hα, hβ, plaquetteAngle_def]

/-- Linear 3-cube blocking operator $\mathcal{M}'_{\mathrm{K}}$ along direction `μ`: sums the even
and odd fine 3-cubes when `μ` belongs to the cube directions, and restricts to the $\mu$-even slice
otherwise. -/
def cubeBlockMap (d : ℕ) (L : Fin d → ℕ) (μ : Fin d) :
    (TorusSite d (doubleExtent L μ) → CubeIdx d → ℝ) →ₗ[ℝ] (TorusSite d L → CubeIdx d → ℝ) where
  toFun ψ X c :=
    if c.1.1 = μ ∨ c.1.2.1 = μ ∨ c.1.2.2 = μ then
      ψ (embedEven L μ X) c + ψ (embedOdd L μ X) c
    else
      ψ (embedEven L μ X) c
  map_add' ψ₁ ψ₂ := by
    ext X c; by_cases h : c.1.1 = μ ∨ c.1.2.1 = μ ∨ c.1.2.2 = μ <;> simp [h, add_add_add_comm]
  map_smul' r ψ := by
    ext X c; by_cases h : c.1.1 = μ ∨ c.1.2.1 = μ ∨ c.1.2.2 = μ <;> simp [h, mul_add]

/-- Coboundary intertwining identity $\mathrm{d}_{\mathrm{c}} \mathcal{M}_{\mathrm{K}} =
\mathcal{M}'_{\mathrm{K}} \mathrm{d}_{\mathrm{f}}$: the coarse 3-cube coboundary of a blocked
2-cochain equals the blocked fine 3-cube coboundary. -/
theorem cubeCoboundary_angleBlockMap {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (φ : TorusSite d (doubleExtent L μ) → FaceIdx d → ℝ) :
    cubeCoboundary (angleBlockMap d L μ φ) = cubeBlockMap d L μ (cubeCoboundary φ) := by
  ext X ⟨⟨α, β, γ⟩, hαβ, hβγ⟩
  have hαγ : α < γ := lt_trans hαβ hβγ
  rcases eq_or_ne α μ with rfl | hα
  · have hβ : β ≠ α := (ne_of_lt hαβ).symm
    have hγ : γ ≠ α := (ne_of_lt hαγ).symm
    simp only [cubeCoboundary_def, cubeBlockMap, angleBlockMap, LinearMap.coe_mk, AddHom.coe_mk,
      true_or, hβ, hγ, or_self, ↓reduceIte, shift_embedEven_self, shift_embedOdd_self,
      shift_embedEven_of_ne L hβ, shift_embedOdd_of_ne L hβ,
      shift_embedEven_of_ne L hγ, shift_embedOdd_of_ne L hγ]
    ring
  · rcases eq_or_ne β μ with rfl | hβ
    · have hγ : γ ≠ β := (ne_of_lt hβγ).symm
      simp only [cubeCoboundary_def, cubeBlockMap, angleBlockMap, LinearMap.coe_mk, AddHom.coe_mk,
        true_or, or_true, hα, hγ, or_self, ↓reduceIte, shift_embedEven_self, shift_embedOdd_self,
        shift_embedEven_of_ne L hα, shift_embedOdd_of_ne L hα,
        shift_embedEven_of_ne L hγ, shift_embedOdd_of_ne L hγ]
      ring
    · rcases eq_or_ne γ μ with rfl | hγ
      · simp only [cubeCoboundary_def, cubeBlockMap, angleBlockMap, LinearMap.coe_mk, AddHom.coe_mk,
          or_true, hα, hβ, or_self, ↓reduceIte, shift_embedEven_self, shift_embedOdd_self,
          shift_embedEven_of_ne L hα, shift_embedOdd_of_ne L hα,
          shift_embedEven_of_ne L hβ, shift_embedOdd_of_ne L hβ]
        ring
      · simp [cubeCoboundary_def, cubeBlockMap, angleBlockMap, hα, hβ, hγ]

/-- Coarse Bianchi inheritance: if a fine 2-cochain `φ` is coclosed (`cubeCoboundary φ = 0`), then
its blocked coarse 2-cochain `angleBlockMap d L μ φ` is automatically coclosed. -/
theorem cubeCoboundary_angleBlockMap_eq_zero {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) {φ : TorusSite d (doubleExtent L μ) → FaceIdx d → ℝ}
    (hφ : cubeCoboundary φ = 0) :
    cubeCoboundary (angleBlockMap d L μ φ) = 0 := by
  rw [cubeCoboundary_angleBlockMap, hφ, map_zero]

private def zmodDoubleParityEquiv (n : ℕ) [NeZero n] : ZMod n ⊕ ZMod n ≃ ZMod (2 * n) where
  toFun s := match s with
    | Sum.inl a => ((2 * a.val : ℕ) : ZMod (2 * n))
    | Sum.inr a => ((2 * a.val : ℕ) : ZMod (2 * n)) + 1
  invFun z :=
    if z.val % 2 = 0 then Sum.inl ((z.val / 2 : ℕ) : ZMod n)
    else Sum.inr ((z.val / 2 : ℕ) : ZMod n)
  left_inv s := by
    rcases s with a | a
    · have hlt : 2 * a.val < 2 * n := by have := ZMod.val_lt a; omega
      have hval : (((2 * a.val : ℕ) : ZMod (2 * n))).val = 2 * a.val := ZMod.val_natCast_of_lt hlt
      dsimp only
      rw [hval]; simp
    · have hlt : 2 * a.val + 1 < 2 * n := by have := ZMod.val_lt a; omega
      have hval : (((2 * a.val : ℕ) : ZMod (2 * n)) + 1).val = 2 * a.val + 1 := by
        simpa [Nat.cast_add] using ZMod.val_natCast_of_lt hlt
      have hmod : (2 * a.val + 1) % 2 = 1 := by omega
      have hdiv : (2 * a.val + 1) / 2 = a.val := by omega
      dsimp only
      rw [hval, hmod, hdiv]; simp
  right_inv z := by
    have hzlt : z.val / 2 < n := by have := ZMod.val_lt z; omega
    have hval : (((z.val / 2 : ℕ) : ZMod n)).val = z.val / 2 := ZMod.val_natCast_of_lt hzlt
    by_cases hpar : z.val % 2 = 0
    · simp only [hpar, ↓reduceIte]
      apply ZMod.val_injective
      have hlt : 2 * (z.val / 2) < 2 * n := by omega
      rw [hval, ZMod.val_natCast_of_lt hlt]; omega
    · simp only [hpar, ↓reduceIte]
      apply ZMod.val_injective
      have hlt : 2 * (z.val / 2) + 1 < 2 * n := by omega
      have heq : (((2 * (z.val / 2) : ℕ) : ZMod (2 * n)) + 1).val = 2 * (z.val / 2) + 1 := by
        simpa [Nat.cast_add] using ZMod.val_natCast_of_lt hlt
      rw [hval, heq]; omega

private def zmodCastEquiv {m n : ℕ} (h : m = n) : ZMod m ≃ ZMod n where
  toFun := cast (congrArg ZMod h)
  invFun := cast (congrArg ZMod h.symm)
  left_inv z := by subst h; rfl
  right_inv z := by subst h; rfl

private lemma embedEven_update_of_ne {d : ℕ} (L : Fin d → ℕ) {μ α : Fin d} (hα : α ≠ μ)
    (X : TorusSite d L) (a : ZMod (L α)) :
    embedEven L μ (Function.update X α a) =
      Function.update (embedEven L μ X) α (zmodCastEquiv (doubleExtent_of_ne L hα).symm a) := by
  ext γ
  rcases eq_or_ne γ α with rfl | hγα
  · simp [embedEven_apply_of_ne L hα, zmodCastEquiv]
  · rcases eq_or_ne γ μ with rfl | hγμ
    · simp [hγα, embedEven_apply_self]
    · simp [hγα, embedEven_apply_of_ne L hγμ]

private lemma embedOdd_update_of_ne {d : ℕ} (L : Fin d → ℕ) {μ α : Fin d} (hα : α ≠ μ)
    (X : TorusSite d L) (a : ZMod (L α)) :
    embedOdd L μ (Function.update X α a) =
      Function.update (embedOdd L μ X) α (zmodCastEquiv (doubleExtent_of_ne L hα).symm a) := by
  ext γ
  rcases eq_or_ne γ α with rfl | hγα
  · simp [embedOdd_apply_of_ne L hα, embedEven_apply_of_ne L hα, zmodCastEquiv]
  · rcases eq_or_ne γ μ with rfl | hγμ
    · simp [hγα, embedOdd_apply_self, embedEven_apply_self]
    · simp [hγα, embedOdd_apply_of_ne L hγμ, embedEven_apply_of_ne L hγμ]

private lemma embedEven_update_self {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (X : TorusSite d L) (a : ZMod (L μ)) :
    embedEven L μ (Function.update X μ a) =
      Function.update (embedEven L μ X) μ
        (zmodCastEquiv (doubleExtent_self L μ).symm
          (zmodDoubleParityEquiv (L μ) (Sum.inl a))) := by
  ext γ
  rcases eq_or_ne γ μ with rfl | hγμ
  · apply ZMod.val_injective
    have hlt : 2 * a.val < 2 * L γ := by have := ZMod.val_lt a; omega
    rw [val_embedEven_self, Function.update_self, Function.update_self]
    change 2 * a.val = (cast (congrArg ZMod (doubleExtent_self L γ).symm)
      ((2 * a.val : ℕ) : ZMod (2 * L γ))).val
    rw [val_cast_zmod (doubleExtent_self L γ).symm, ZMod.val_natCast_of_lt hlt]
  · simp [hγμ, embedEven_apply_of_ne L hγμ]

private lemma embedOdd_update_self {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (X : TorusSite d L) (a : ZMod (L μ)) :
    embedOdd L μ (Function.update X μ a) =
      Function.update (embedEven L μ X) μ
        (zmodCastEquiv (doubleExtent_self L μ).symm
          (zmodDoubleParityEquiv (L μ) (Sum.inr a))) := by
  ext γ
  rcases eq_or_ne γ μ with rfl | hγμ
  · apply ZMod.val_injective
    have hlt : 2 * a.val + 1 < 2 * L γ := by have := ZMod.val_lt a; omega
    have hval : (((2 * a.val : ℕ) : ZMod (2 * L γ)) + 1).val = 2 * a.val + 1 := by
      simpa [Nat.cast_add] using ZMod.val_natCast_of_lt hlt
    rw [val_embedOdd_self, Function.update_self, Function.update_self]
    change 2 * a.val + 1 = (cast (congrArg ZMod (doubleExtent_self L γ).symm)
      (((2 * a.val : ℕ) : ZMod (2 * L γ)) + 1)).val
    rw [val_cast_zmod (doubleExtent_self L γ).symm, hval]
  · simp [hγμ, embedOdd_apply_of_ne L hγμ, embedEven_apply_of_ne L hγμ]

/-- Two-torus plane-flux inheritance: on every coordinate plane `f : FaceIdx d`, the coarse plane
flux of `angleBlockMap d L μ φ` through `X₀` equals the fine plane flux of `φ` through
`embedEven L μ X₀`. -/
theorem planeFluxSum_angleBlockMap {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (φ : TorusSite d (doubleExtent L μ) → FaceIdx d → ℝ)
    (X₀ : TorusSite d L) (f : FaceIdx d) :
    planeFluxSum (angleBlockMap d L μ φ) X₀ f =
      planeFluxSum φ (embedEven L μ X₀) f := by
  rcases f with ⟨⟨α, β⟩, hαβ⟩
  have hne : α ≠ β := ne_of_lt hαβ
  rw [planeFluxSum_def, planeFluxSum_def]
  dsimp only
  rcases eq_or_ne α μ with rfl | hα
  · have hβ : β ≠ α := hne.symm
    simp only [angleBlockMap, true_or, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
    rw [← (zmodCastEquiv (doubleExtent_self L α).symm).sum_comp,
      ← (zmodDoubleParityEquiv (L α)).sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [← (zmodCastEquiv (doubleExtent_of_ne L hβ).symm).sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [embedEven_update_of_ne L hβ, embedEven_update_self]
    · rw [← (zmodCastEquiv (doubleExtent_of_ne L hβ).symm).sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [embedOdd_update_of_ne L hβ, embedOdd_update_self]
  · rcases eq_or_ne β μ with rfl | hβ
    · simp only [angleBlockMap, or_true, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
      rw [← (zmodCastEquiv (doubleExtent_of_ne L hα).symm).sum_comp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← (zmodCastEquiv (doubleExtent_self L β).symm).sum_comp,
        ← (zmodDoubleParityEquiv (L β)).sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [embedEven_update_self, embedOdd_update_self, embedEven_update_of_ne L hα]
    · simp only [angleBlockMap, hα, hβ, or_self, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
      rw [← (zmodCastEquiv (doubleExtent_of_ne L hα).symm).sum_comp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← (zmodCastEquiv (doubleExtent_of_ne L hβ).symm).sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [embedEven_update_of_ne L hβ, embedEven_update_of_ne L hα]

/-! ### Two-Dimensional $2 \times 2$ Block Refinement and Transporter Invariance -/

/-- Equivalence between the $2 \times 2$ Wilson-loop blocking constraint $P_{\mathrm{c}} =
P_4 P_3 P_2 P_1$ and the solved refinement equation $P_3 = P_4^{-1} P_{\mathrm{c}} (P_2 P_1)^{-1}$
in any group `G`. -/
theorem block2d_plaquette_iff {G : Type*} [Group G] (P_c P₁ P₂ P₃ P₄ : G) :
    P_c = P₄ * P₃ * P₂ * P₁ ↔ P₃ = P₄⁻¹ * P_c * (P₂ * P₁)⁻¹ := by
  constructor <;> intro h <;> subst h <;> group

/-- Algebraic identity for sequential two-step $2 \times 2$ block refinement: setting
$P_1 = G_L^{-1} F$, $P_2 = G_L$, $P_3 = G_R^{-1} P_{\mathrm{c}} F^{-1}$, and $P_4 = G_R$
satisfies both $P_4 P_3 P_2 P_1 = P_{\mathrm{c}}$ and
$P_3 = P_4^{-1} P_{\mathrm{c}} (P_2 P_1)^{-1}$. -/
theorem block2d_sequential_identities {G : Type*} [Group G] (P_c F G_L G_R : G) :
    G_R * (G_R⁻¹ * P_c * F⁻¹) * G_L * (G_L⁻¹ * F) = P_c ∧
      G_R⁻¹ * P_c * F⁻¹ = G_R⁻¹ * P_c * (G_L * (G_L⁻¹ * F))⁻¹ := by
  constructor <;> group

/-- Two successive calls to `refineLinks` on a 2D torus (first along `0`, then along `1`) realize
the exact $2 \times 2$ block plaquettes $P_1 = G_L^{-1} F$, $P_2 = G_L$,
$P_3 = G_R^{-1} P_{\mathrm{c}} F^{-1}$, and $P_4 = G_R$ whose ordered product equals
$P_{\mathrm{c}}(X)$. -/
theorem plaquette_twoStepRefine2D {L : Fin 2 → ℕ} [∀ α, NeZero (L α)] {G : Type*} [Group G]
    (U_c : LinkField 2 L G)
    (F₀ : RefinementFreeVars 2 L 0 G)
    (F₁ : RefinementFreeVars 2 (doubleExtent L 0) 1 G) (X : TorusSite 2 L) :
    let U₂ := refineLinks 1 (refineLinks 0 U_c F₀) F₁
    let F := F₀ X ⟨1, by decide⟩
    let G_L := (F₁ (embedEven L 0 X) ⟨0, by decide⟩)⁻¹
    let G_R := (F₁ (embedOdd L 0 X) ⟨0, by decide⟩)⁻¹
    let P₁ := plaquette U₂ (embedOdd (doubleExtent L 0) 1 (embedEven L 0 X)) 0 1
    let P₂ := plaquette U₂ (embedEven (doubleExtent L 0) 1 (embedEven L 0 X)) 0 1
    let P₃ := plaquette U₂ (embedOdd (doubleExtent L 0) 1 (embedOdd L 0 X)) 0 1
    let P₄ := plaquette U₂ (embedEven (doubleExtent L 0) 1 (embedOdd L 0 X)) 0 1
    P₁ = G_L⁻¹ * F ∧ P₂ = G_L ∧ P₃ = G_R⁻¹ * plaquette U_c X 0 1 * F⁻¹ ∧ P₄ = G_R ∧
      P₄ * P₃ * P₂ * P₁ = plaquette U_c X 0 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  dsimp only
  have hP₁ : plaquette (refineLinks 1 (refineLinks 0 U_c F₀) F₁)
      (embedOdd (doubleExtent L 0) 1 (embedEven L 0 X)) 0 1 =
      F₁ (embedEven L 0 X) ⟨0, h01⟩ * F₀ X ⟨1, h10⟩ := by
    rw [plaquette_swap _ _ 1 0, plaquette_refineLinks_odd_partner h01,
      plaquette_swap _ _ 0 1, plaquette_refineLinks_even h10]
    group
  have hP₂ : plaquette (refineLinks 1 (refineLinks 0 U_c F₀) F₁)
      (embedEven (doubleExtent L 0) 1 (embedEven L 0 X)) 0 1 =
      (F₁ (embedEven L 0 X) ⟨0, h01⟩)⁻¹ := by
    rw [plaquette_swap _ _ 1 0, plaquette_refineLinks_even h01]
  have hP₃ : plaquette (refineLinks 1 (refineLinks 0 U_c F₀) F₁)
      (embedOdd (doubleExtent L 0) 1 (embedOdd L 0 X)) 0 1 =
      F₁ (embedOdd L 0 X) ⟨0, h01⟩ * plaquette U_c X 0 1 * (F₀ X ⟨1, h10⟩)⁻¹ := by
    rw [plaquette_swap _ _ 1 0, plaquette_refineLinks_odd_partner h01,
      plaquette_swap _ _ 0 1, plaquette_refineLinks_odd_partner h10]
    group
  have hP₄ : plaquette (refineLinks 1 (refineLinks 0 U_c F₀) F₁)
      (embedEven (doubleExtent L 0) 1 (embedOdd L 0 X)) 0 1 =
      (F₁ (embedOdd L 0 X) ⟨0, h01⟩)⁻¹ := by
    rw [plaquette_swap _ _ 1 0, plaquette_refineLinks_even h01]
  rw [hP₁, hP₂, hP₃, hP₄]
  refine ⟨by group, rfl, by group, rfl, by group⟩

/-- Reparametrization bijection $(F, G_L, G_R) \mapsto (G_L^{-1} F, G_L, G_R)$ relating sequential
two-step refinement coordinates and direct $2 \times 2$ block plaquette coordinates
$(P_1, P_2, P_4)$. -/
def block2dParamEquiv (G : Type*) [Group G] : G × G × G ≃ G × G × G where
  toFun p := (p.2.1⁻¹ * p.1, p.2.1, p.2.2)
  invFun q := (q.2.1 * q.1, q.2.1, q.2.2)
  left_inv := fun ⟨F, G_L, G_R⟩ ↦ by simp
  right_inv := fun ⟨P₁, P₂, P₄⟩ ↦ by simp

@[simp, grind =]
theorem block2dParamEquiv_apply {G : Type*} [Group G] (F G_L G_R : G) :
    block2dParamEquiv G (F, G_L, G_R) = (G_L⁻¹ * F, G_L, G_R) := by rfl

@[simp, grind =]
theorem block2dParamEquiv_symm_apply {G : Type*} [Group G] (P₁ P₂ P₄ : G) :
    (block2dParamEquiv G).symm (P₁, P₂, P₄) = (P₂ * P₁, P₂, P₄) := by rfl

/-- On any second-countable compact topological group `G`, the $2 \times 2$ block reparametrization
`block2dParamEquiv G` preserves product normalized Haar measure. -/
theorem measurePreserving_block2dParamEquiv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] :
    MeasurePreserving (block2dParamEquiv G)
      ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G)))
      ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G))) := by
  let μG := TauCeti.haarProb G
  have hskew : MeasurePreserving (fun p : (G × G) × G ↦ (p.1, p.1.1⁻¹ * p.2))
      ((μG.prod μG).prod μG) ((μG.prod μG).prod μG) :=
    (MeasurePreserving.id (μG.prod μG)).skew_product (by fun_prop)
      (Filter.Eventually.of_forall fun q ↦ (measurePreserving_mul_left μG q.1⁻¹).map_eq)
  convert (Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap using 1
  funext ⟨F, G_L, G_R⟩; rfl

/-- Specialization of `measurePreserving_block2dParamEquiv` to `TauCeti.SU2`. -/
theorem measurePreserving_block2dParamEquiv_su2 :
    MeasurePreserving (block2dParamEquiv TauCeti.SU2)
      ((TauCeti.haarProb TauCeti.SU2).prod
        ((TauCeti.haarProb TauCeti.SU2).prod (TauCeti.haarProb TauCeti.SU2)))
      ((TauCeti.haarProb TauCeti.SU2).prod
        ((TauCeti.haarProb TauCeti.SU2).prod (TauCeti.haarProb TauCeti.SU2))) := by
  have : SecondCountableTopology TauCeti.SU2 :=
    TopologicalSpace.secondCountableTopology_induced
      TauCeti.SU2 (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  exact measurePreserving_block2dParamEquiv TauCeti.SU2

end Papers.arxiv_2609_35722
