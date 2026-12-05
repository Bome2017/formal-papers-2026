module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet-Hoang Tran, "A divisorial domain with
   non-Pr\"ufer normalization", arXiv:2611.11357 (v1), https://arxiv.org/abs/2611.11357.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.KrullDimension.DimensionDrop
public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer
public import PaperLib.RingTheory.RegularLocalRing.PowerSeries
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.Algebra.Module.Injective.Envelope.Existence
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.Length
public import TauCeti.RingTheory.MatlisDuality.Endomorphism
public import TauCeti.RingTheory.MatlisDuality.FiniteLength

/-!
# Surjective Derivation and Construction of the Local Domain

This module formalizes Section 2 of Viet-Hoang Tran's paper *"A divisorial domain with non-Prüfer
normalization"* (`arXiv:2611.11357v1`).

For a prime $p$, we set $k = \mathbf{F}_p(t_1, t_2, \ldots)$ (`baseField p`),
$S = k\llbracket x, y \rrbracket$ (`powerSeriesRing p`), and $E = E_S(k)$ (`hullModule p`).
We prove that $E$ is countable, construct a surjective $\mathbf{F}_p$-derivation
$\delta : S \to E$ via Kähler differentials and injectivity of $E$, and define the subring
$R = \ker \delta$ (`RingR p`). We establish that $R$ is a two-dimensional local domain of
characteristic $p$ with fraction field $\mathrm{Frac}(S)$, integral closure $S$, and
that $S$ is not a Prüfer domain.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2611_11357

noncomputable section

section BaseAndPowerSeries

/-- The base field $k = \mathbf{F}_p(t_1, t_2, \ldots)$ of rational functions in countably many
indeterminates over $\mathbf{F}_p$. -/
abbrev baseField (p : ℕ) := FractionRing (MvPolynomial ℕ (ZMod p))

/-- The $i$-th transcendental generator $t_i \in k$. -/
@[expose]
def tVar (p : ℕ) (i : ℕ) : baseField p :=
  algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) (MvPolynomial.X i)

theorem tVar_def (p i : ℕ) :
    tVar p i = algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) (MvPolynomial.X i) :=
  rfl

/-- The two-variable formal power series ring $S = k\llbracket x, y \rrbracket$. -/
abbrev powerSeriesRing (p : ℕ) := MvPowerSeries (Fin 2) (baseField p)

/-- The first coordinate variable $x \in S$. -/
@[expose]
def xVar (p : ℕ) : powerSeriesRing p := MvPowerSeries.X 0

theorem xVar_def (p : ℕ) : xVar p = MvPowerSeries.X 0 := rfl

/-- The second coordinate variable $y \in S$. -/
@[expose]
def yVar (p : ℕ) : powerSeriesRing p := MvPowerSeries.X 1

theorem yVar_def (p : ℕ) : yVar p = MvPowerSeries.X 1 := rfl

theorem charP_baseField (p : ℕ) [Fact p.Prime] : CharP (baseField p) p :=
  charP_of_injective_algebraMap
    (IsFractionRing.injective (MvPolynomial ℕ (ZMod p)) (baseField p)) p

theorem charP_powerSeriesRing (p : ℕ) [Fact p.Prime] : CharP (powerSeriesRing p) p := by
  have := charP_baseField p
  exact charP_of_injective_algebraMap (fun _ _ h ↦ MvPowerSeries.C_injective h) p

theorem countable_baseField (p : ℕ) [Fact p.Prime] : Countable (baseField p) := by
  have : Countable (MvPolynomial ℕ (ZMod p)) :=
    Function.Injective.countable (f := AddMonoidAlgebra.coeff) fun p₁ p₂ h ↦ by
      cases p₁; cases p₂; congr
  refine Function.Surjective.countable (f := fun x : MvPolynomial ℕ (ZMod p) ×
      MvPolynomial ℕ (ZMod p) ↦ algebraMap _ (baseField p) x.1 / algebraMap _ (baseField p) x.2)
    fun z ↦ ?_
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := MvPolynomial ℕ (ZMod p)) z
  exact ⟨(a, b), hab⟩

theorem isRegularLocalRing_powerSeriesRing (p : ℕ) [Fact p.Prime] :
    IsRegularLocalRing (powerSeriesRing p) :=
  MvPowerSeries.isRegularLocalRing_of_field (baseField p) (Fin 2)

theorem uniqueFactorizationMonoid_powerSeriesRing (p : ℕ) [Fact p.Prime] :
    UniqueFactorizationMonoid (powerSeriesRing p) :=
  MvPowerSeries.uniqueFactorizationMonoid_field (baseField p) (Fin 2)

theorem isIntegrallyClosed_powerSeriesRing (p : ℕ) [Fact p.Prime] :
    IsIntegrallyClosed (powerSeriesRing p) :=
  let _ := uniqueFactorizationMonoid_powerSeriesRing p
  UniqueFactorizationMonoid.instIsIntegrallyClosed

theorem isAdicComplete_powerSeriesRing (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (IsLocalRing.maximalIdeal (powerSeriesRing p)) (powerSeriesRing p) :=
  MvPowerSeries.isAdicComplete_maximalIdeal

theorem ringKrullDim_powerSeriesRing (p : ℕ) [Fact p.Prime] :
    ringKrullDim (powerSeriesRing p) = 2 :=
  MvPowerSeries.ringKrullDim_fin_of_field (baseField p) 2

end BaseAndPowerSeries

section Countability

/-- Every module of finite length over a local ring with countable residue field is countable. -/
theorem countable_of_isFiniteLength {A : Type*} [CommRing A] [IsLocalRing A]
    (hres : Countable (IsLocalRing.ResidueField A)) {M : Type*} [AddCommGroup M] [Module A M]
    (hM : IsFiniteLength A M) : Countable M := by
  induction hM with
  | of_subsingleton => infer_instance
  | @of_simple_quotient M _ _ N _ _ ih =>
    have hcountN : Countable N := ih
    obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule A (M ⧸ N)›
    have hm_eq : 𝔪 = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal h𝔪
    have hcountQ : Countable (M ⧸ N) := by
      rw [hm_eq] at e
      exact e.toEquiv.symm.countable_iff.mp hres
    let s : M ⧸ N → M := Function.surjInv N.mkQ_surjective
    have hs : ∀ q : M ⧸ N, N.mkQ (s q) = q := Function.surjInv_eq N.mkQ_surjective
    let f : M → N × (M ⧸ N) := fun m ↦
      (⟨m - s (N.mkQ m), (Submodule.Quotient.eq _).mp (by
        change N.mkQ m = N.mkQ (s (N.mkQ m))
        exact (hs (N.mkQ m)).symm)⟩, N.mkQ m)
    refine Function.Injective.countable (f := f) fun m₁ m₂ h ↦ ?_
    have hq : N.mkQ m₁ = N.mkQ m₂ := congrArg Prod.snd h
    have hn : m₁ - s (N.mkQ m₁) = m₂ - s (N.mkQ m₂) := congrArg (fun p ↦ (p.1 : M)) h
    rw [hq] at hn
    exact sub_left_inj.mp hn

/-- The canonical injective hull $E = E_S(k)$ of the residue field of $S$. -/
@[expose]
def hullModule (p : ℕ) [Fact p.Prime] : Type :=
  (TauCeti.exists_isInjectiveEnvelope (powerSeriesRing p)
    (IsLocalRing.ResidueField (powerSeriesRing p))).choose

/-- Additive abelian group structure on the injective hull $E = E_S(k)$. -/
scoped instance instAddCommGroupHullModule (p : ℕ) [Fact p.Prime] :
    AddCommGroup (hullModule p) :=
  (TauCeti.exists_isInjectiveEnvelope (powerSeriesRing p)
    (IsLocalRing.ResidueField (powerSeriesRing p))).choose_spec.choose

/-- $S$-module structure on the injective hull $E = E_S(k)$. -/
scoped instance instModuleHullModule (p : ℕ) [Fact p.Prime] :
    Module (powerSeriesRing p) (hullModule p) :=
  (TauCeti.exists_isInjectiveEnvelope (powerSeriesRing p)
    (IsLocalRing.ResidueField (powerSeriesRing p))).choose_spec.choose_spec.choose

/-- $\mathbf{F}_p$-module structure on $E$ induced via the base algebra map. -/
scoped instance instModuleZModHullModule (p : ℕ) [Fact p.Prime] :
    Module (ZMod p) (hullModule p) :=
  Module.compHom (hullModule p) (algebraMap (ZMod p) (powerSeriesRing p))

scoped instance instIsScalarTowerZModHullModule (p : ℕ) [Fact p.Prime] :
    IsScalarTower (ZMod p) (powerSeriesRing p) (hullModule p) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The canonical embedding $k \hookrightarrow E$ into the injective hull. -/
def hullEmbed (p : ℕ) [Fact p.Prime] :
    IsLocalRing.ResidueField (powerSeriesRing p) →ₗ[powerSeriesRing p] hullModule p :=
  (TauCeti.exists_isInjectiveEnvelope (powerSeriesRing p)
    (IsLocalRing.ResidueField (powerSeriesRing p))).choose_spec.choose_spec.choose_spec.choose

theorem hullEmbed_isInjectiveEnvelope (p : ℕ) [Fact p.Prime] :
    TauCeti.IsInjectiveEnvelope (hullEmbed p) :=
  (TauCeti.exists_isInjectiveEnvelope (powerSeriesRing p)
    (IsLocalRing.ResidueField (powerSeriesRing p))).choose_spec.choose_spec
    |>.choose_spec.choose_spec

theorem countable_residueField_powerSeriesRing (p : ℕ) [Fact p.Prime] :
    Countable (IsLocalRing.ResidueField (powerSeriesRing p)) := by
  have := countable_baseField p
  refine Function.Surjective.countable
    (f := algebraMap (baseField p) (IsLocalRing.ResidueField (powerSeriesRing p))) fun x ↦ ?_
  obtain ⟨g, rfl⟩ := IsLocalRing.residue_surjective x
  refine ⟨g.constantCoeff, ?_⟩
  rw [IsScalarTower.algebraMap_apply (baseField p) (powerSeriesRing p)
    (IsLocalRing.ResidueField (powerSeriesRing p))]
  change IsLocalRing.residue (powerSeriesRing p) (MvPowerSeries.C g.constantCoeff) =
    IsLocalRing.residue (powerSeriesRing p) g
  symm
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, map_sub, MvPowerSeries.constantCoeff_C,
    sub_self]
  exact Ideal.zero_mem _

theorem countable_hullModule (p : ℕ) [Fact p.Prime] : Countable (hullModule p) := by
  have hS_reg : IsRegularLocalRing (powerSeriesRing p) := isRegularLocalRing_powerSeriesRing p
  have hS_noeth : IsNoetherianRing (powerSeriesRing p) := inferInstance
  have hι : TauCeti.IsInjectiveEnvelope (hullEmbed p) := hullEmbed_isInjectiveEnvelope p
  have hres : Countable (IsLocalRing.ResidueField (powerSeriesRing p)) :=
    countable_residueField_powerSeriesRing p
  have hlayer : ∀ j : ℕ, Countable
      (Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
        (IsLocalRing.maximalIdeal (powerSeriesRing p) ^ j :
          Ideal (powerSeriesRing p))) := by
    intro j
    let J := IsLocalRing.maximalIdeal (powerSeriesRing p) ^ j
    have hfinJ : IsFiniteLength (powerSeriesRing p) (powerSeriesRing p ⧸ J) :=
      TauCeti.isFiniteLength_quotient_maximalIdeal_pow j
    have hlen : Module.length (powerSeriesRing p)
        ((powerSeriesRing p ⧸ J) →ₗ[powerSeriesRing p] hullModule p) ≠ ⊤ := by
      rw [hι.length_linearMap, Module.length_ne_top_iff]
      exact hfinJ
    have hfinHom : IsFiniteLength (powerSeriesRing p)
        ((powerSeriesRing p ⧸ J) →ₗ[powerSeriesRing p] hullModule p) :=
      Module.length_ne_top_iff.mp hlen
    have hcountHom : Countable
        ((powerSeriesRing p ⧸ J) →ₗ[powerSeriesRing p] hullModule p) :=
      countable_of_isFiniteLength hres hfinHom
    exact (J.quotientLinearMapEquivTorsionBySet (hullModule p)).toEquiv.countable_iff.mp
      hcountHom
  have hσ : Countable (Σ j : ℕ, Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
      (IsLocalRing.maximalIdeal (powerSeriesRing p) ^ j : Ideal (powerSeriesRing p))) :=
    inferInstance
  refine Function.Surjective.countable
    (f := fun z : Σ j : ℕ, Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
      (IsLocalRing.maximalIdeal (powerSeriesRing p) ^ j : Ideal (powerSeriesRing p)) ↦
      (z.2 : hullModule p)) fun x ↦ ?_
  obtain ⟨j, hj⟩ := ((IsLocalRing.maximalIdeal (powerSeriesRing p)).primaryComponent_mem
    (hullModule p) x).mp (hι.mem_primaryComponent x)
  exact ⟨⟨j, ⟨x, hj⟩⟩, rfl⟩

end Countability

section SurjectiveDerivation

open scoped nonZeroDivisors

private theorem field_deriv_wellDef {K : Type*} [Field K]
    (a₁ b₁ da₁ db₁ a₂ b₂ da₂ db₂ : K) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hab : b₂ * a₁ = b₁ * a₂)
    (hdab : b₂ * da₁ + a₁ * db₂ = b₁ * da₂ + a₂ * db₁) :
    (da₁ * b₁ - a₁ * db₁) / b₁ ^ 2 = (da₂ * b₂ - a₂ * db₂) / b₂ ^ 2 := by
  field_simp
  rw [← sub_eq_zero]
  linear_combination (b₁ * b₂) * hdab - (b₂ * db₁ + b₁ * db₂) * hab

private def baseFieldDerivFun (p : ℕ) [Fact p.Prime] (j : ℕ) (x : baseField p) : baseField p :=
  let A := MvPolynomial ℕ (ZMod p)
  let d := MvPolynomial.pderiv (R := ZMod p) j
  Localization.liftOn x (fun a (b : A⁰) ↦
    (algebraMap A (baseField p) (d a) * algebraMap A (baseField p) (b : A) -
      algebraMap A (baseField p) a * algebraMap A (baseField p) (d (b : A))) /
      (algebraMap A (baseField p) (b : A)) ^ 2) fun {a₁ a₂} {b₁ b₂} h ↦ by
    obtain ⟨c, hc⟩ := (Localization.r_iff_exists).mp h
    have hab : (b₂ : A) * a₁ = (b₁ : A) * a₂ :=
      mul_left_cancel₀ (nonZeroDivisors.ne_zero c.prop) hc
    have hdab : d ((b₂ : A) * a₁) = d ((b₁ : A) * a₂) := congrArg d hab
    simp only [Derivation.leibniz, smul_eq_mul] at hdab
    have hb₁ : algebraMap A (baseField p) (b₁ : A) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A (baseField p))).mpr
        (nonZeroDivisors.ne_zero b₁.prop)
    have hb₂ : algebraMap A (baseField p) (b₂ : A) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A (baseField p))).mpr
        (nonZeroDivisors.ne_zero b₂.prop)
    have hab' := congrArg (algebraMap A (baseField p)) hab
    have hdab' := congrArg (algebraMap A (baseField p)) hdab
    simp only [map_add, map_mul] at hab' hdab'
    exact field_deriv_wellDef _ _ _ _ _ _ _ _ hb₁ hb₂ hab' hdab'

private theorem field_deriv_add {K : Type*} [Field K]
    (a₁ b₁ da₁ db₁ a₂ b₂ da₂ db₂ : K) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    ((a₁ * db₂ + b₂ * da₁ + (a₂ * db₁ + b₁ * da₂)) * (b₁ * b₂) -
      (a₁ * b₂ + a₂ * b₁) * (b₁ * db₂ + b₂ * db₁)) / (b₁ * b₂) ^ 2 =
      (da₁ * b₁ - a₁ * db₁) / b₁ ^ 2 + (da₂ * b₂ - a₂ * db₂) / b₂ ^ 2 := by
  field_simp
  ring

private theorem field_deriv_leibniz {K : Type*} [Field K]
    (a₁ b₁ da₁ db₁ a₂ b₂ da₂ db₂ : K) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    ((a₁ * da₂ + a₂ * da₁) * (b₁ * b₂) -
        (a₁ * a₂) * (b₁ * db₂ + b₂ * db₁)) /
        (b₁ * b₂) ^ 2 =
      (a₁ / b₁) * ((da₂ * b₂ - a₂ * db₂) / b₂ ^ 2) +
        (a₂ / b₂) * ((da₁ * b₁ - a₁ * db₁) / b₁ ^ 2) := by
  field_simp
  ring

private theorem baseFieldDerivFun_div (p : ℕ) [Fact p.Prime] (j : ℕ)
    (a b : MvPolynomial ℕ (ZMod p)) (hb : b ≠ 0) :
    baseFieldDerivFun p j
        (algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) a /
          algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b) =
      (algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p)
            (MvPolynomial.pderiv (R := ZMod p) j a) *
          algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b -
        algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) a *
          algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p)
            (MvPolynomial.pderiv (R := ZMod p) j b)) /
        (algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b) ^ 2 := by
  let b' : (MvPolynomial ℕ (ZMod p))⁰ := ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩
  have hmk : algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) a /
      algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b = Localization.mk a b' := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk, baseFieldDerivFun, Localization.liftOn_mk]

private def baseFieldDeriv (p : ℕ) [Fact p.Prime] (j : ℕ) :
    Derivation (ZMod p) (baseField p) (baseField p) where
  toFun := baseFieldDerivFun p j
  map_add' x y := by
    obtain ⟨a₁, b₁, hb₁, rfl⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial ℕ (ZMod p)) x
    obtain ⟨a₂, b₂, hb₂, rfl⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial ℕ (ZMod p)) y
    have hb₁0 : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁
    have hb₂0 : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂
    have hb₁' : algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb₁0
    have hb₂' : algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb₂0
    have hadd : algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) a₁ /
          algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b₁ +
        algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) a₂ /
          algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b₂ =
        algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) (a₁ * b₂ + a₂ * b₁) /
          algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) (b₁ * b₂) := by
      simp only [map_add, map_mul]
      rw [div_add_div _ _ hb₁' hb₂', mul_comm (algebraMap _ _ b₁)]
    rw [hadd, baseFieldDerivFun_div p j _ _ (mul_ne_zero hb₁0 hb₂0),
      baseFieldDerivFun_div p j _ _ hb₁0, baseFieldDerivFun_div p j _ _ hb₂0]
    simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul]
    let f := algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p)
    let d := MvPolynomial.pderiv (R := ZMod p) j
    exact field_deriv_add (f a₁) (f b₁) (f (d a₁)) (f (d b₁))
      (f a₂) (f b₂) (f (d a₂)) (f (d b₂)) hb₁' hb₂'
  map_smul' c x := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ℕ (ZMod p)) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hc : c • (algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) a /
        algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b) =
        algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) (c • a) /
          algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul,
        IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial ℕ (ZMod p)) (baseField p),
        mul_div_assoc]
    rw [hc, baseFieldDerivFun_div p j _ _ hb0, baseFieldDerivFun_div p j _ _ hb0,
      (MvPolynomial.pderiv (R := ZMod p) j).map_smul c a]
    simp only [Algebra.smul_def, map_mul, RingHom.id_apply,
      IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial ℕ (ZMod p)) (baseField p)]
    ring
  map_one_eq_zero' := by
    have h1 : (1 : baseField p) =
        algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) 1 /
          algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) 1 := by
      simp
    change baseFieldDerivFun p j 1 = 0
    rw [h1, baseFieldDerivFun_div p j _ _ one_ne_zero]
    simp
  leibniz' x y := by
    obtain ⟨a₁, b₁, hb₁, rfl⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial ℕ (ZMod p)) x
    obtain ⟨a₂, b₂, hb₂, rfl⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial ℕ (ZMod p)) y
    have hb₁0 : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁
    have hb₂0 : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂
    have hmul : (algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) a₁ /
          algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b₁) *
        (algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) a₂ /
          algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b₂) =
        algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) (a₁ * a₂) /
          algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) (b₁ * b₂) := by
      simp only [map_mul]
      ring
    have hb₁' : algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb₁0
    have hb₂' : algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) b₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb₂0
    change baseFieldDerivFun p j _ = _ • baseFieldDerivFun p j _ + _ • baseFieldDerivFun p j _
    rw [hmul, baseFieldDerivFun_div p j _ _ (mul_ne_zero hb₁0 hb₂0),
      baseFieldDerivFun_div p j _ _ hb₁0, baseFieldDerivFun_div p j _ _ hb₂0]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
    let f := algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p)
    let d := MvPolynomial.pderiv (R := ZMod p) j
    convert field_deriv_leibniz (f a₁) (f b₁) (f (d a₁)) (f (d b₁))
      (f a₂) (f b₂) (f (d a₂)) (f (d b₂)) hb₁' hb₂' using 2

private theorem baseFieldDeriv_tVar (p : ℕ) [Fact p.Prime] (i j : ℕ) :
    baseFieldDeriv p j (tVar p i) = if i = j then 1 else 0 := by
  have h1 : tVar p i = algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) (MvPolynomial.X i) /
      algebraMap (MvPolynomial ℕ (ZMod p)) (baseField p) 1 := by
    simp [tVar]
  change baseFieldDerivFun p j (tVar p i) = _
  rw [h1, baseFieldDerivFun_div p j _ _ one_ne_zero]
  simp only [map_one, Derivation.map_one_eq_zero, map_zero, mul_zero, sub_zero, mul_one, one_pow,
    div_one]
  by_cases hij : i = j
  · subst hij
    rw [MvPolynomial.pderiv_X_self, map_one, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
  · rw [MvPolynomial.pderiv_X_of_ne hij, map_zero,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]

private def coeffDeriv (p : ℕ) [Fact p.Prime] (j : ℕ) :
    Derivation (ZMod p) (powerSeriesRing p) (powerSeriesRing p) where
  toFun f := (fun α ↦ baseFieldDeriv p j (MvPowerSeries.coeff α f) : powerSeriesRing p)
  map_add' f g := by
    ext α
    change baseFieldDeriv p j (MvPowerSeries.coeff α (f + g)) =
      baseFieldDeriv p j (MvPowerSeries.coeff α f) +
        baseFieldDeriv p j (MvPowerSeries.coeff α g)
    rw [map_add, map_add]
  map_smul' c f := by
    ext α
    simp only [RingHom.id_apply, MvPowerSeries.coeff_apply]
    change baseFieldDeriv p j (c • MvPowerSeries.coeff α f) = c • baseFieldDeriv p j (f α)
    rw [(baseFieldDeriv p j).map_smul c _]
    rfl
  map_one_eq_zero' := by
    ext α
    change baseFieldDeriv p j (MvPowerSeries.coeff α 1) = 0
    by_cases hα : α = 0
    · subst hα
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_one,
        Derivation.map_one_eq_zero]
    · rw [MvPowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ False.elim (hα h)), map_zero]
  leibniz' f g := by
    ext α
    classical
    let df : powerSeriesRing p := fun α ↦ baseFieldDeriv p j (MvPowerSeries.coeff α f)
    let dg : powerSeriesRing p := fun α ↦ baseFieldDeriv p j (MvPowerSeries.coeff α g)
    change baseFieldDeriv p j (MvPowerSeries.coeff α (f * g)) =
      MvPowerSeries.coeff α (f • dg + g • df)
    rw [MvPowerSeries.coeff_mul, map_sum, smul_eq_mul, smul_eq_mul, map_add,
      MvPowerSeries.coeff_mul, mul_comm g, MvPowerSeries.coeff_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm (MvPowerSeries.coeff x.2 g)]
    rfl

private theorem coeffDeriv_C_tVar (p : ℕ) [Fact p.Prime] (i j : ℕ) :
    coeffDeriv p j (MvPowerSeries.C (tVar p i)) = if i = j then 1 else 0 := by
  ext α
  change baseFieldDeriv p j (MvPowerSeries.coeff α (MvPowerSeries.C (tVar p i))) = _
  by_cases hα : α = 0
  · subst hα
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C,
      baseFieldDeriv_tVar]
    split_ifs <;> simp
  · rw [MvPowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ False.elim (hα h)), map_zero]
    split_ifs with hij
    · simp [MvPowerSeries.coeff_one, hα]
    · simp

private theorem linearIndependent_kaehler_tVar (p : ℕ) [Fact p.Prime] :
    LinearIndependent (powerSeriesRing p)
      (fun i : ℕ ↦ KaehlerDifferential.D (ZMod p) (powerSeriesRing p)
        (MvPowerSeries.C (tVar p i))) := by
  rw [linearIndependent_iff']
  intro s c hc j hj
  let φ : Ω[powerSeriesRing p ⁄ ZMod p] →ₗ[powerSeriesRing p] powerSeriesRing p :=
    (coeffDeriv p j).liftKaehlerDifferential
  have hφ : φ (∑ i ∈ s, c i • KaehlerDifferential.D (ZMod p) (powerSeriesRing p)
      (MvPowerSeries.C (tVar p i))) = 0 := by
    rw [hc, map_zero]
  simp only [map_sum, map_smul, φ, Derivation.liftKaehlerDifferential_comp_D, coeffDeriv_C_tVar,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hj, ite_true] at hφ
  exact hφ

/-- There exists an $\mathbf{F}_p$-derivation $\delta : S \to E$ which is surjective as a map of
additive groups. -/
theorem exists_surjective_derivation (p : ℕ) [Fact p.Prime] :
    ∃ δ : Derivation (ZMod p) (powerSeriesRing p) (hullModule p), Function.Surjective δ := by
  have hcount : Countable (hullModule p) := countable_hullModule p
  have hne : Nonempty (hullModule p) := ⟨0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (hullModule p)
  let v : ℕ → Ω[powerSeriesRing p ⁄ ZMod p] := fun i ↦
    KaehlerDifferential.D (ZMod p) (powerSeriesRing p) (MvPowerSeries.C (tVar p i))
  have hv : LinearIndependent (powerSeriesRing p) v := linearIndependent_kaehler_tVar p
  let inc : (ℕ →₀ powerSeriesRing p) →ₗ[powerSeriesRing p] Ω[powerSeriesRing p ⁄ ZMod p] :=
    Finsupp.linearCombination (powerSeriesRing p) v
  have hinc : Function.Injective inc := hv
  let g₀ : (ℕ →₀ powerSeriesRing p) →ₗ[powerSeriesRing p] hullModule p :=
    Finsupp.linearCombination (powerSeriesRing p) e
  have hinj : Module.Injective (powerSeriesRing p) (hullModule p) :=
    (hullEmbed_isInjectiveEnvelope p).moduleInjective
  obtain ⟨ψ, hψ⟩ := Module.Injective.extension_property (powerSeriesRing p) (hullModule p)
    (ℕ →₀ powerSeriesRing p) Ω[powerSeriesRing p ⁄ ZMod p] inc hinc g₀
  refine ⟨ψ.compDer (KaehlerDifferential.D (ZMod p) (powerSeriesRing p)), fun y ↦ ?_⟩
  obtain ⟨i, rfl⟩ := he y
  refine ⟨MvPowerSeries.C (tVar p i), ?_⟩
  change ψ (v i) = e i
  have h1 : ψ (inc (Finsupp.single i 1)) = g₀ (Finsupp.single i 1) :=
    LinearMap.congr_fun hψ (Finsupp.single i 1)
  simpa [inc, g₀] using h1

end SurjectiveDerivation

section RingRConstruction

/-- The chosen surjective $\mathbf{F}_p$-derivation $\delta : S \to E$. -/
def chosenDerivation (p : ℕ) [Fact p.Prime] :
    Derivation (ZMod p) (powerSeriesRing p) (hullModule p) :=
  (exists_surjective_derivation p).choose

theorem chosenDerivation_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (chosenDerivation p) :=
  (exists_surjective_derivation p).choose_spec

/-- The subring $R = \ker \delta \subseteq S$ as an $\mathbf{F}_p$-subalgebra of $S$. -/
def subringR (p : ℕ) [Fact p.Prime] : Subalgebra (ZMod p) (powerSeriesRing p) where
  carrier := {s : powerSeriesRing p | chosenDerivation p s = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Derivation.map_one_eq_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq, Derivation.map_algebraMap]

/-- The local domain $R = \ker \delta$ as a type. -/
abbrev RingR (p : ℕ) [Fact p.Prime] := subringR p

theorem mem_subringR_iff (p : ℕ) [Fact p.Prime] (s : powerSeriesRing p) :
    s ∈ subringR p ↔ chosenDerivation p s = 0 :=
  Iff.rfl

theorem charP_RingR (p : ℕ) [Fact p.Prime] : CharP (RingR p) p :=
  (Algebra.charP_iff (ZMod p) (RingR p) p).mp inferInstance

theorem isDomain_RingR (p : ℕ) [Fact p.Prime] : IsDomain (RingR p) :=
  inferInstance

private theorem inv_mem_subringR_of_isUnit (p : ℕ) [Fact p.Prime] {r : RingR p}
    (hr : IsUnit (r : powerSeriesRing p)) :
    ((hr.unit⁻¹ : (powerSeriesRing p)ˣ) : powerSeriesRing p) ∈ subringR p := by
  rw [mem_subringR_iff]
  have h1 : (r : powerSeriesRing p) * ((hr.unit⁻¹ : (powerSeriesRing p)ˣ) : powerSeriesRing p) =
      1 := by
    simp
  have hder : chosenDerivation p
      ((r : powerSeriesRing p) *
        ((hr.unit⁻¹ : (powerSeriesRing p)ˣ) : powerSeriesRing p)) = 0 := by
    rw [h1, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, (mem_subringR_iff p r).mp r.prop, smul_zero, add_zero] at hder
  have h2 : ((hr.unit⁻¹ : (powerSeriesRing p)ˣ) : powerSeriesRing p) * (r : powerSeriesRing p) =
      1 := by
    simp
  calc chosenDerivation p ((hr.unit⁻¹ : (powerSeriesRing p)ˣ) : powerSeriesRing p)
      = (1 : powerSeriesRing p) •
          chosenDerivation p ((hr.unit⁻¹ : (powerSeriesRing p)ˣ) : powerSeriesRing p) :=
        (one_smul _ _).symm
    _ = (((hr.unit⁻¹ : (powerSeriesRing p)ˣ) : powerSeriesRing p) * (r : powerSeriesRing p)) •
          chosenDerivation p ((hr.unit⁻¹ : (powerSeriesRing p)ˣ) : powerSeriesRing p) := by
        rw [h2]
    _ = ((hr.unit⁻¹ : (powerSeriesRing p)ˣ) : powerSeriesRing p) •
          ((r : powerSeriesRing p) •
            chosenDerivation p ((hr.unit⁻¹ : (powerSeriesRing p)ˣ) : powerSeriesRing p)) :=
        mul_smul _ _ _
    _ = 0 := by rw [hder, smul_zero]

private theorem isUnit_RingR_iff (p : ℕ) [Fact p.Prime] (r : RingR p) :
    IsUnit r ↔ IsUnit (r : powerSeriesRing p) := by
  refine ⟨fun h ↦ h.map (subringR p).subtype, fun hr ↦ ?_⟩
  let uinv : RingR p := ⟨_, inv_mem_subringR_of_isUnit p hr⟩
  refine ⟨⟨r, uinv, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · simp [uinv]
  · simp [uinv]

theorem isLocalRing_RingR (p : ℕ) [Fact p.Prime] : IsLocalRing (RingR p) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun r ↦ ?_
  rw [isUnit_RingR_iff, isUnit_RingR_iff]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self (r : powerSeriesRing p)

scoped instance instIsLocalRingRingR (p : ℕ) [Fact p.Prime] : IsLocalRing (RingR p) :=
  isLocalRing_RingR p

theorem maximalIdeal_RingR (p : ℕ) [Fact p.Prime] :
    IsLocalRing.maximalIdeal (RingR p) =
      (IsLocalRing.maximalIdeal (powerSeriesRing p)).comap (subringR p).subtype := by
  ext r
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_RingR_iff, ← mem_nonunits_iff,
    ← IsLocalRing.mem_maximalIdeal, Ideal.mem_comap]
  rfl

theorem pow_prime_mem_RingR (p : ℕ) [Fact p.Prime] (s : powerSeriesRing p) :
    s ^ p ∈ subringR p := by
  rw [mem_subringR_iff, Derivation.leibniz_pow]
  have hp : (p : powerSeriesRing p) = 0 := by
    have := charP_powerSeriesRing p
    exact CharP.cast_eq_zero (powerSeriesRing p) p
  rw [← Nat.cast_smul_eq_nsmul (powerSeriesRing p), hp, zero_smul]

theorem isIntegral_powerSeriesRing_of_RingR (p : ℕ) [Fact p.Prime] :
    Algebra.IsIntegral (RingR p) (powerSeriesRing p) := by
  refine ⟨fun s ↦ ?_⟩
  have hp_pos : 0 < p := (Fact.out (p := Nat.Prime p)).pos
  refine ⟨Polynomial.X ^ p - Polynomial.C ⟨s ^ p, pow_prime_mem_RingR p s⟩, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ hp_pos.ne'
  · simp

theorem x_pow_prime_mul_mem_RingR (p : ℕ) [Fact p.Prime] (s : powerSeriesRing p) :
    ∃ N : ℕ, xVar p ^ (p * N) ∈ subringR p ∧ xVar p ^ (p * N) * s ∈ subringR p := by
  have hι := hullEmbed_isInjectiveEnvelope p
  obtain ⟨N, hN⟩ := ((IsLocalRing.maximalIdeal (powerSeriesRing p)).primaryComponent_mem
    (hullModule p) (chosenDerivation p s)).mp (hι.mem_primaryComponent _)
  refine ⟨N, ?_, ?_⟩
  · rw [mul_comm, pow_mul]
    exact pow_prime_mem_RingR p (xVar p ^ N)
  · rw [mem_subringR_iff, Derivation.leibniz]
    have hpow_mem : xVar p ^ (p * N) ∈ subringR p := by
      rw [mul_comm, pow_mul]
      exact pow_prime_mem_RingR p (xVar p ^ N)
    rw [(mem_subringR_iff p _).mp hpow_mem, smul_zero, add_zero]
    have hx_mem : xVar p ∈ IsLocalRing.maximalIdeal (powerSeriesRing p) :=
      MvPowerSeries.X_mem_maximalIdeal (baseField p) 0
    have hle : N ≤ p * N := Nat.le_mul_of_pos_left N (Fact.out (p := Nat.Prime p)).pos
    have hx_pow : xVar p ^ (p * N) ∈ IsLocalRing.maximalIdeal (powerSeriesRing p) ^ N :=
      Ideal.pow_le_pow_right hle (Ideal.pow_mem_pow hx_mem (p * N))
    exact (Submodule.mem_torsionBySet_iff _ _).mp hN ⟨_, hx_pow⟩

theorem isFractionRing_RingR (p : ℕ) [Fact p.Prime] :
    IsFractionRing (RingR p) (FractionRing (powerSeriesRing p)) := by
  let K := FractionRing (powerSeriesRing p)
  have : FaithfulSMul (RingR p) K := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq (RingR p) (powerSeriesRing p) K]
    exact (IsFractionRing.injective (powerSeriesRing p) K).comp Subtype.coe_injective
  refine IsFractionRing.of_field (RingR p) K fun z ↦ ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := powerSeriesRing p) z
  obtain ⟨N₁, -, ha'⟩ := x_pow_prime_mul_mem_RingR p a
  obtain ⟨N₂, -, hb'⟩ := x_pow_prime_mul_mem_RingR p b
  let N := N₁ + N₂
  have hx₁ : xVar p ^ (p * N₁) ∈ subringR p := by
    rw [mul_comm, pow_mul]; exact pow_prime_mem_RingR p (xVar p ^ N₁)
  have hx₂ : xVar p ^ (p * N₂) ∈ subringR p := by
    rw [mul_comm, pow_mul]; exact pow_prime_mem_RingR p (xVar p ^ N₂)
  let aR : RingR p := ⟨xVar p ^ (p * N) * a, by
    have : xVar p ^ (p * N) * a = xVar p ^ (p * N₂) * (xVar p ^ (p * N₁) * a) := by
      simp only [N, mul_add, pow_add]; ring
    rw [this]
    exact (subringR p).mul_mem hx₂ ha'⟩
  let bR : RingR p := ⟨xVar p ^ (p * N) * b, by
    have : xVar p ^ (p * N) * b = xVar p ^ (p * N₁) * (xVar p ^ (p * N₂) * b) := by
      simp only [N, mul_add, pow_add]; ring
    rw [this]
    exact (subringR p).mul_mem hx₁ hb'⟩
  have hx_ne : xVar p ≠ 0 := by
    intro h
    have := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h
    simp [xVar] at this
  refine ⟨aR, bR, ?_⟩
  rw [IsScalarTower.algebraMap_apply (RingR p) (powerSeriesRing p) K,
    IsScalarTower.algebraMap_apply (RingR p) (powerSeriesRing p) K]
  change _ = algebraMap (powerSeriesRing p) K (aR : powerSeriesRing p) /
      algebraMap (powerSeriesRing p) K (bR : powerSeriesRing p)
  have hx_pow_ne : algebraMap (powerSeriesRing p) K (xVar p ^ (p * N)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (pow_ne_zero _ hx_ne)
  dsimp [aR, bR]
  rw [map_mul, map_mul, mul_div_mul_left _ _ hx_pow_ne]

private theorem isIntegralClosure_powerSeriesRing (p : ℕ) [Fact p.Prime] :
    let _ := isFractionRing_RingR p
    IsIntegralClosure (powerSeriesRing p) (RingR p) (FractionRing (powerSeriesRing p)) := by
  have := isIntegrallyClosed_powerSeriesRing p
  have := isIntegral_powerSeriesRing_of_RingR p
  let K := FractionRing (powerSeriesRing p)
  refine ⟨IsFractionRing.injective (powerSeriesRing p) K, fun {x} ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · exact (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed (powerSeriesRing p)› hx.tower_top
  · rintro ⟨y, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := RingR p) y).map
      (IsScalarTower.toAlgHom (RingR p) (powerSeriesRing p) K)

/-- The integral closure of $R$ in $\mathrm{Frac}(R)$ is isomorphic as a ring to
$S = k\llbracket x, y \rrbracket$. -/
def integralClosure_RingR_equiv (p : ℕ) [Fact p.Prime] :
    integralClosure (RingR p) (FractionRing (RingR p)) ≃+* powerSeriesRing p := by
  have := isFractionRing_RingR p
  have := isIntegralClosure_powerSeriesRing p
  let K := FractionRing (powerSeriesRing p)
  let eK : FractionRing (RingR p) ≃ₐ[RingR p] K := FractionRing.algEquiv (RingR p) K
  let e₁ : integralClosure (RingR p) (FractionRing (RingR p)) ≃ₐ[RingR p]
      integralClosure (RingR p) K :=
    AlgEquiv.ofAlgHom
      { toFun := fun ⟨x, hx⟩ ↦ ⟨eK x, hx.map eK.toAlgHom⟩
        map_one' := Subtype.ext (map_one eK)
        map_mul' := fun x y ↦ Subtype.ext (map_mul eK x.1 y.1)
        map_zero' := Subtype.ext (map_zero eK)
        map_add' := fun x y ↦ Subtype.ext (map_add eK x.1 y.1)
        commutes' := fun r ↦ Subtype.ext (eK.commutes r) }
      { toFun := fun ⟨y, hy⟩ ↦ ⟨eK.symm y, hy.map eK.symm.toAlgHom⟩
        map_one' := Subtype.ext (map_one eK.symm)
        map_mul' := fun x y ↦ Subtype.ext (map_mul eK.symm x.1 y.1)
        map_zero' := Subtype.ext (map_zero eK.symm)
        map_add' := fun x y ↦ Subtype.ext (map_add eK.symm x.1 y.1)
        commutes' := fun r ↦ Subtype.ext (eK.symm.commutes r) }
      (by ext ⟨x, hx⟩; exact eK.apply_symm_apply x)
      (by ext ⟨y, hy⟩; exact eK.symm_apply_apply y)
  let e₂ : integralClosure (RingR p) K ≃ₐ[RingR p] powerSeriesRing p :=
    (IsIntegralClosure.equiv (RingR p) (powerSeriesRing p) K
      (integralClosure (RingR p) K)).symm
  exact (e₁.trans e₂).toRingEquiv

/-- The Krull dimension of $R$ is $2$. -/
theorem ringKrullDim_RingR (p : ℕ) [Fact p.Prime] : ringKrullDim (RingR p) = 2 := by
  have := isIntegral_powerSeriesRing_of_RingR p
  have : FaithfulSMul (RingR p) (powerSeriesRing p) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact Subtype.coe_injective
  rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := RingR p)
    (S := powerSeriesRing p)]
  exact ringKrullDim_powerSeriesRing p

/-- The power series ring $S = k\llbracket x, y \rrbracket$ is not a Prüfer domain. -/
theorem not_isPruferDomain_powerSeriesRing (p : ℕ) [Fact p.Prime] :
    ¬ IsPruferDomain (powerSeriesRing p) := by
  intro hPrufer
  have hVal : ValuationRing (powerSeriesRing p) :=
    valuationRing_iff_isPruferDomain_and_isLocalRing.mpr ⟨hPrufer, inferInstance⟩
  rcases ValuationRing.dvd_total (xVar p) (yVar p) with hxy | hyx
  · exact MvPowerSeries.X_notMem_span_X_of_ne (R := baseField p) (by decide : (1 : Fin 2) ≠ 0)
      (Ideal.mem_span_singleton.mpr hxy)
  · exact MvPowerSeries.X_notMem_span_X_of_ne (R := baseField p) (by decide : (0 : Fin 2) ≠ 1)
      (Ideal.mem_span_singleton.mpr hyx)

end RingRConstruction

end

end Papers.arxiv_2611_11357
