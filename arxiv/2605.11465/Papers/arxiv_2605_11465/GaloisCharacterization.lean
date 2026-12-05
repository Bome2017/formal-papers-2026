module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Sihem Mesnager, Chunming
   Tang, Xuemin Zheng, "Beyond Polynomials: Optimal Locally Recoverable Codes from Good Rational
   Functions", arXiv:2605.11465 (v2), https://arxiv.org/abs/2605.11465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Papers.arxiv_2605_11465.EvalP1
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import Mathlib.Data.Rat.Floor
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Galois Characterization of Rational Splitting

This module formalizes the Galois orbit analysis of rational places of `Fq(x)` over `Fq(h(x))`
when `Fq(x) / Fq(h(x))` is a Galois extension.

## Main declarations

- `Papers.arxiv_2605_11465.placeOrbit`, `placeOrbitFin`, `orbitsFin`, `shortOrbitsFin`,
  `longOrbitsFin`: orbits of `Gal(K(x) / K(h))` acting on the rational places `Option K ≃ ℙ¹(K)`
  and their classification into short (`card < deg h`) and long (`card = deg h`) orbits.
- `Papers.arxiv_2605_11465.card_shortOrbitsFin_le_three` and
  `Papers.arxiv_2605_11465.card_orbitsFin_eq`: at most three short orbits occur, and the total
  orbit count is `⌈(q + 1) / deg h⌉` when at most one short orbit occurs and
  `⌈(q + 1) / deg h⌉ + 1` when two or three short orbits occur.
- `Papers.arxiv_2605_11465.ncard_tSplitOne_eq_piecewise`: exact piecewise formula for
  `# T¹_split(h)` in terms of `q`, `deg h`, and the short-orbit count `V_s`.
- `Papers.arxiv_2605_11465.ncard_tSplitOne_le_floor_div`,
  `Papers.arxiv_2605_11465.ncard_tSplitOne_eq_floor_div_iff_of_not_dvd`,
  `Papers.arxiv_2605_11465.ncard_tSplitOne_eq_floor_div_iff_of_dvd`: upper bound
  `⌊(q + 1) / deg h⌋` and characterization of equality.

## Source correspondence

Formalizes Section 5.1 (`maina.tex`, `arXiv:2605.11465v2`, lines
1175–1295):
- Theorem `\ref{3 short}` (`maina.tex:1182-1258`)
- Corollary `\ref{good 3}` (`maina.tex:1264-1278`)
- Remark `\ref{remark bound}` (`maina.tex:1282-1294`)
-/

public section

namespace Papers.arxiv_2605_11465

open scoped IntermediateField

section GaloisOrbits

variable {K : Type*} [Field K]

/-- If `RatFunc K / K⟮h⟯` is Galois (in particular algebraic), then `h` cannot be constant. -/
theorem ne_C_of_isGalois (h : RatFunc K) [IsGalois K⟮h⟯ (RatFunc K)] :
    ¬ ∃ c : K, h = RatFunc.C c := by
  rintro ⟨c, rfl⟩
  have hbot : K⟮RatFunc.C c⟯ = ⊥ := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr ?_) bot_le
    rw [← RatFunc.algebraMap_eq_C]
    exact IntermediateField.algebraMap_mem _ c
  have hXint : IsIntegral K⟮RatFunc.C c⟯ (RatFunc.X : RatFunc K) := IsGalois.integral _ _
  let e : K⟮RatFunc.C c⟯ ≃ₐ[K] K :=
    (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv K (RatFunc K))
  have he_comm : (algebraMap K (RatFunc K)).comp e.toRingHom =
      algebraMap K⟮RatFunc.C c⟯ (RatFunc K) := by
    ext y
    have hy : algebraMap K K⟮RatFunc.C c⟯ (e y) = y := by
      apply e.injective
      simp [AlgEquiv.commutes]
    conv_rhs => rw [← hy]
    exact (IsScalarTower.algebraMap_apply K K⟮RatFunc.C c⟯ (RatFunc K) (e y)).symm
  obtain ⟨p, hp_monic, hp_root⟩ := hXint
  have hXintK : IsIntegral K (RatFunc.X : RatFunc K) := by
    refine ⟨p.map e.toRingHom, hp_monic.map e.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map, he_comm]
    exact hp_root
  exact RatFunc.transcendental_X hXintK.isAlgebraic

/-- When `RatFunc K / K⟮h⟯` is Galois, `ratDeg h` is positive. -/
theorem ratDeg_pos_of_isGalois (h : RatFunc K) [IsGalois K⟮h⟯ (RatFunc K)] :
    0 < ratDeg h :=
  ratDeg_pos_iff_ne_C.mpr (ne_C_of_isGalois h)

/-- The orbit of `a : Option K` (representing a rational place via `placeP1 K`) under the action
of `Gal(K(x) / K(h))`. -/
def placeOrbit (h : RatFunc K) (a : Option K) : Set (Option K) :=
  {b : Option K | ∃ σ : RatFunc K ≃ₐ[K⟮h⟯] RatFunc K, σ • placeP1 K a = placeP1 K b}

lemma placeOrbit_def (h : RatFunc K) (a : Option K) :
    placeOrbit h a =
      {b : Option K | ∃ σ : RatFunc K ≃ₐ[K⟮h⟯] RatFunc K, σ • placeP1 K a = placeP1 K b} := by
  rfl

@[simp]
lemma mem_placeOrbit_iff {h : RatFunc K} {a b : Option K} :
    b ∈ placeOrbit h a ↔
      ∃ σ : RatFunc K ≃ₐ[K⟮h⟯] RatFunc K, σ • placeP1 K a = placeP1 K b := by
  rw [placeOrbit_def, Set.mem_ofPred_eq]

/-- Finite-set version of `placeOrbit` when `K` is finite. -/
noncomputable def placeOrbitFin [Fintype K] (h : RatFunc K) (a : Option K) :
    Finset (Option K) :=
  (Set.toFinite (placeOrbit h a)).toFinset

lemma placeOrbitFin_def [Fintype K] (h : RatFunc K) (a : Option K) :
    placeOrbitFin h a = (Set.toFinite (placeOrbit h a)).toFinset := by rfl

@[simp]
lemma coe_placeOrbitFin [Fintype K] (h : RatFunc K) (a : Option K) :
    (placeOrbitFin h a : Set (Option K)) = placeOrbit h a :=
  Set.Finite.coe_toFinset _

@[simp]
lemma mem_placeOrbitFin_iff [Fintype K] {h : RatFunc K} {a b : Option K} :
    b ∈ placeOrbitFin h a ↔
      ∃ σ : RatFunc K ≃ₐ[K⟮h⟯] RatFunc K, σ • placeP1 K a = placeP1 K b := by
  rw [placeOrbitFin_def, Set.Finite.mem_toFinset, mem_placeOrbit_iff]

lemma mem_placeOrbitFin_self [Fintype K] (h : RatFunc K) (a : Option K) :
    a ∈ placeOrbitFin h a :=
  mem_placeOrbitFin_iff.mpr ⟨1, one_smul _ _⟩

lemma placeOrbitFin_nonempty [Fintype K] (h : RatFunc K) (a : Option K) :
    (placeOrbitFin h a).Nonempty :=
  ⟨a, mem_placeOrbitFin_self h a⟩

lemma mem_placeOrbitFin_symm [Fintype K] {h : RatFunc K} {a b : Option K}
    (hab : b ∈ placeOrbitFin h a) : a ∈ placeOrbitFin h b := by
  obtain ⟨σ, hσ⟩ := mem_placeOrbitFin_iff.mp hab
  exact mem_placeOrbitFin_iff.mpr ⟨σ⁻¹, by simp [← hσ]⟩

lemma mem_placeOrbitFin_trans [Fintype K] {h : RatFunc K} {a b c : Option K}
    (hab : b ∈ placeOrbitFin h a) (hbc : c ∈ placeOrbitFin h b) :
    c ∈ placeOrbitFin h a := by
  obtain ⟨σ, hσ⟩ := mem_placeOrbitFin_iff.mp hab
  obtain ⟨τ, hτ⟩ := mem_placeOrbitFin_iff.mp hbc
  exact mem_placeOrbitFin_iff.mpr ⟨τ * σ, by rw [mul_smul, hσ, hτ]⟩

lemma placeOrbitFin_eq_iff [Fintype K] (h : RatFunc K) (a b : Option K) :
    placeOrbitFin h a = placeOrbitFin h b ↔ b ∈ placeOrbitFin h a := by
  constructor
  · intro heq
    rw [heq]
    exact mem_placeOrbitFin_self h b
  · intro hab
    ext c
    exact ⟨fun hac ↦ mem_placeOrbitFin_trans (mem_placeOrbitFin_symm hab) hac,
      fun hbc ↦ mem_placeOrbitFin_trans hab hbc⟩

/-- The set of all `Gal(K(x) / K(h))`-orbits on `Option K ≃ ℙ¹(K)`. -/
noncomputable def orbitsFin [Fintype K] [DecidableEq K] (h : RatFunc K) :
    Finset (Finset (Option K)) :=
  Finset.univ.image (placeOrbitFin h)

lemma orbitsFin_def [Fintype K] [DecidableEq K] (h : RatFunc K) :
    orbitsFin h = Finset.univ.image (placeOrbitFin h) := by rfl

@[simp]
lemma mem_orbitsFin_iff [Fintype K] [DecidableEq K] {h : RatFunc K} {O : Finset (Option K)} :
    O ∈ orbitsFin h ↔ ∃ a : Option K, placeOrbitFin h a = O := by
  rw [orbitsFin_def, Finset.mem_image]
  simp

/-- The short orbits of `Gal(K(x) / K(h))` on `ℙ¹(K)`, i.e., those of size `< deg h`. -/
noncomputable def shortOrbitsFin [Fintype K] [DecidableEq K] (h : RatFunc K) :
    Finset (Finset (Option K)) :=
  (orbitsFin h).filter fun O ↦ O.card < ratDeg h

lemma shortOrbitsFin_def [Fintype K] [DecidableEq K] (h : RatFunc K) :
    shortOrbitsFin h = (orbitsFin h).filter fun O ↦ O.card < ratDeg h := by rfl

@[simp]
lemma mem_shortOrbitsFin_iff [Fintype K] [DecidableEq K] {h : RatFunc K}
    {O : Finset (Option K)} :
    O ∈ shortOrbitsFin h ↔ O ∈ orbitsFin h ∧ O.card < ratDeg h := by
  rw [shortOrbitsFin_def, Finset.mem_filter]

/-- The long orbits of `Gal(K(x) / K(h))` on `ℙ¹(K)`, i.e., those of size `deg h`. -/
noncomputable def longOrbitsFin [Fintype K] [DecidableEq K] (h : RatFunc K) :
    Finset (Finset (Option K)) :=
  (orbitsFin h).filter fun O ↦ O.card = ratDeg h

lemma longOrbitsFin_def [Fintype K] [DecidableEq K] (h : RatFunc K) :
    longOrbitsFin h = (orbitsFin h).filter fun O ↦ O.card = ratDeg h := by rfl

@[simp]
lemma mem_longOrbitsFin_iff [Fintype K] [DecidableEq K] {h : RatFunc K}
    {O : Finset (Option K)} :
    O ∈ longOrbitsFin h ↔ O ∈ orbitsFin h ∧ O.card = ratDeg h := by
  rw [longOrbitsFin_def, Finset.mem_filter]

lemma orbitsFin_pairwiseDisjoint [Fintype K] [DecidableEq K] (h : RatFunc K) :
    (orbitsFin h : Set (Finset (Option K))).PairwiseDisjoint id := by
  intro O₁ hO₁ O₂ hO₂ hne
  obtain ⟨a₁, rfl⟩ := mem_orbitsFin_iff.mp (Finset.mem_coe.mp hO₁)
  obtain ⟨a₂, rfl⟩ := mem_orbitsFin_iff.mp (Finset.mem_coe.mp hO₂)
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  exact ((placeOrbitFin_eq_iff h a₁ x).mpr hx₁).trans ((placeOrbitFin_eq_iff h a₂ x).mpr hx₂).symm

lemma biUnion_orbitsFin [Fintype K] [DecidableEq K] (h : RatFunc K) :
    (orbitsFin h).biUnion id = Finset.univ := by
  ext a
  simp only [Finset.mem_biUnion, id_eq, mem_orbitsFin_iff, Finset.mem_univ, iff_true]
  exact ⟨placeOrbitFin h a, ⟨a, rfl⟩, mem_placeOrbitFin_self h a⟩

/-- The sum of the sizes of all `Gal(K(x) / K(h))`-orbits on `ℙ¹(K)` is `q + 1`. -/
theorem sum_card_orbitsFin [Fintype K] [DecidableEq K] (h : RatFunc K) :
    ∑ O ∈ orbitsFin h, O.card = Fintype.card K + 1 := by
  have hcard := Finset.card_biUnion (orbitsFin_pairwiseDisjoint h)
  simp only [id_eq] at hcard
  rw [← hcard, biUnion_orbitsFin h, Finset.card_univ, Fintype.card_option]

lemma card_orbit_pos [Fintype K] [DecidableEq K] {h : RatFunc K} {O : Finset (Option K)}
    (hO : O ∈ orbitsFin h) : 0 < O.card := by
  obtain ⟨a, rfl⟩ := mem_orbitsFin_iff.mp hO
  exact (placeOrbitFin_nonempty h a).card_pos

lemma disjoint_shortOrbitsFin_longOrbitsFin [Fintype K] [DecidableEq K] (h : RatFunc K) :
    Disjoint (shortOrbitsFin h) (longOrbitsFin h) := by
  rw [Finset.disjoint_left]
  intro O hS hL
  rw [mem_shortOrbitsFin_iff] at hS
  rw [mem_longOrbitsFin_iff] at hL
  omega

private lemma relativeDegree_placeP1_eq_one (h : RatFunc K) [IsGalois K⟮h⟯ (RatFunc K)]
    (a : Option K) :
    have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h (ne_C_of_isGalois h)
    have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
    TauCeti.Place.relativeDegree K K⟮h⟯ (placeP1 K a) = 1 := by
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h (ne_C_of_isGalois h)
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  have hmul := TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict
    (k := K) (k' := K) (F := K⟮h⟯) (F' := RatFunc K) (placeP1 K a)
  rw [Module.finrank_self, one_mul, placeP1_degree] at hmul
  exact Nat.eq_one_of_mul_eq_one_right hmul.symm

section GaloisProperties

variable [Fintype K] (h : RatFunc K) [IsGalois K⟮h⟯ (RatFunc K)]

/-- Two rational places lie in the same `Gal(K(x) / K(h))`-orbit iff they lie over the same place
of `K(h)`. -/
theorem mem_placeOrbitFin_iff_restrict_eq (a b : Option K) :
    have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h (ne_C_of_isGalois h)
    have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
    b ∈ placeOrbitFin h a ↔
      (placeP1 K a).restrict K K⟮h⟯ = (placeP1 K b).restrict K K⟮h⟯ := by
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h (ne_C_of_isGalois h)
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  rw [mem_placeOrbitFin_iff, ← TauCeti.Place.restrict_eq_iff_exists_smul_eq]

private lemma mem_ratFiberFin_iff [DecidableEq K] {h₀ : RatFunc K} {a b : Option K} :
    a ∈ ratFiberFin h₀ b ↔ ratEval h₀ a = b := by
  rw [← Finset.mem_coe, coe_ratFiberFin, mem_ratFiber_iff]

private lemma mem_tSplitOneFin_iff [DecidableEq K] {h₀ : RatFunc K} {b : Option K} :
    b ∈ tSplitOneFin h₀ ↔ (ratFiberFin h₀ b).card = ratDeg h₀ := by
  rw [← Finset.mem_coe, coe_tSplitOneFin, mem_tSplitOne_iff, ncard_ratFiber_eq_card_ratFiberFin]

/-- Under a Galois extension `K(x) / K(h)`, the orbit of `a` equals the `h`-fiber of `h(a)`. -/
theorem placeOrbitFin_eq_ratFiberFin [DecidableEq K] (a : Option K) :
    placeOrbitFin h a = ratFiberFin h (ratEval h a) := by
  have hh := ne_C_of_isGalois h
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  ext b
  have hres := mem_placeOrbitFin_iff_restrict_eq h a b
  dsimp only at hres
  rw [hres, mem_ratFiberFin_iff]
  have ha : (placeP1 K a).restrict K K⟮h⟯ = placeAdjoin h hh (ratEval h a) :=
    (restrict_placeP1_eq_placeAdjoin_iff h hh a (ratEval h a)).mpr rfl
  have hb : (placeP1 K b).restrict K K⟮h⟯ = placeAdjoin h hh (ratEval h b) :=
    (restrict_placeP1_eq_placeAdjoin_iff h hh b (ratEval h b)).mpr rfl
  rw [ha, hb, (placeAdjoin_injective h hh).eq_iff, eq_comm]

/-- For every `a ∈ ℙ¹(K)`, the orbit size times the ramification index equals `deg h`. -/
theorem card_placeOrbitFin_mul_ramificationIdx_eq (a : Option K) :
    have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h (ne_C_of_isGalois h)
    have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
    (placeOrbitFin h a).card * TauCeti.Place.ramificationIdx K⟮h⟯ (placeP1 K a) = ratDeg h := by
  have hh := ne_C_of_isGalois h
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  let fibSet : Set (TauCeti.Place K (RatFunc K)) :=
    {Q | Q.restrict K K⟮h⟯ = (placeP1 K a).restrict K K⟮h⟯}
  have hbij : Set.BijOn (placeP1 K) (placeOrbit h a) fibSet := by
    refine ⟨fun b hb ↦ ?_, (placeP1_injective K).injOn, fun Q hQ ↦ ?_⟩
    · obtain ⟨σ, hσ⟩ := mem_placeOrbit_iff.mp hb
      rw [← hσ]
      exact TauCeti.Place.restrict_smul σ (placeP1 K a)
    · obtain ⟨σ, hσ⟩ := TauCeti.Place.exists_smul_eq_of_restrict_eq hQ.symm
      have hQdeg : Q.degree = 1 := by
        rw [← hσ, TauCeti.Place.degree_smul, placeP1_degree]
      obtain ⟨b, rfl⟩ := (eq_placeP1_iff_degree_eq_one K Q).mpr hQdeg
      exact ⟨b, mem_placeOrbit_iff.mpr ⟨σ, hσ⟩, rfl⟩
  have hcard : fibSet.ncard = (placeOrbitFin h a).card := by
    rw [← hbij.ncard_eq, ← coe_placeOrbitFin, Set.ncard_coe_finset]
  have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
    (k := K) (F := K⟮h⟯) (placeP1 K a)
  change fibSet.ncard * (TauCeti.Place.ramificationIdx K⟮h⟯ (placeP1 K a) *
    TauCeti.Place.relativeDegree K K⟮h⟯ (placeP1 K a)) = Module.finrank K⟮h⟯ (RatFunc K) at hfund
  rw [hcard, relativeDegree_placeP1_eq_one h a, mul_one, finrank_adjoin_eq_ratDeg] at hfund
  exact hfund

lemma card_orbit_dvd_ratDeg [DecidableEq K] {O : Finset (Option K)} (hO : O ∈ orbitsFin h) :
    O.card ∣ ratDeg h := by
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h (ne_C_of_isGalois h)
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  obtain ⟨a, rfl⟩ := mem_orbitsFin_iff.mp hO
  exact ⟨TauCeti.Place.ramificationIdx K⟮h⟯ (placeP1 K a),
    (card_placeOrbitFin_mul_ramificationIdx_eq h a).symm⟩

lemma card_orbit_le_ratDeg [DecidableEq K] {O : Finset (Option K)} (hO : O ∈ orbitsFin h) :
    O.card ≤ ratDeg h :=
  Nat.le_of_dvd (ratDeg_pos_of_isGalois h) (card_orbit_dvd_ratDeg h hO)

lemma two_mul_card_le_of_mem_shortOrbitsFin [DecidableEq K] {O : Finset (Option K)}
    (hO : O ∈ shortOrbitsFin h) :
    2 * O.card ≤ ratDeg h := by
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h (ne_C_of_isGalois h)
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  obtain ⟨hOorb, hlt⟩ := mem_shortOrbitsFin_iff.mp hO
  obtain ⟨a, rfl⟩ := mem_orbitsFin_iff.mp hOorb
  have hmul := card_placeOrbitFin_mul_ramificationIdx_eq h a
  have hpos := TauCeti.Place.ramificationIdx_pos K⟮h⟯ (placeP1 K a)
  have he2 : 2 ≤ TauCeti.Place.ramificationIdx K⟮h⟯ (placeP1 K a) := by
    by_contra! he1
    have heq1 : TauCeti.Place.ramificationIdx K⟮h⟯ (placeP1 K a) = 1 := by omega
    rw [heq1, mul_one] at hmul
    omega
  rw [← hmul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ he2) (by rw [mul_comm])

lemma shortOrbitsFin_union_longOrbitsFin [DecidableEq K] :
    shortOrbitsFin h ∪ longOrbitsFin h = orbitsFin h := by
  ext O
  simp only [Finset.mem_union, mem_shortOrbitsFin_iff, mem_longOrbitsFin_iff]
  constructor
  · rintro (⟨hO, _⟩ | ⟨hO, _⟩) <;> exact hO
  · intro hO
    have hle := card_orbit_le_ratDeg h hO
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨hO, hlt⟩
    · exact Or.inr ⟨hO, heq⟩

lemma card_shortOrbitsFin_add_card_longOrbitsFin [DecidableEq K] :
    (shortOrbitsFin h).card + (longOrbitsFin h).card = (orbitsFin h).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_shortOrbitsFin_longOrbitsFin h),
    shortOrbitsFin_union_longOrbitsFin h]

end GaloisProperties

end GaloisOrbits

section ThreeShort

variable {K : Type*} [Field K]

private lemma degree_different_adjoin_eq (h : RatFunc K) [IsGalois K⟮h⟯ (RatFunc K)] :
    have hh := ne_C_of_isGalois h
    have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
    let hF : TauCeti.IsFunctionField K K⟮h⟯ :=
      (transcendental_of_ratDeg_pos (ratDeg_pos_iff_ne_C.mpr hh)).isFunctionField_adjoin
    TauCeti.Divisor.degree (TauCeti.Divisor.different K (RatFunc K) hF) =
      2 * (ratDeg h : ℤ) - 2 := by
  have hh := ne_C_of_isGalois h
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have htrans : Transcendental K h := transcendental_of_ratDeg_pos (ratDeg_pos_iff_ne_C.mpr hh)
  let hF : TauCeti.IsFunctionField K K⟮h⟯ := htrans.isFunctionField_adjoin
  have hF' : TauCeti.IsFunctionField K (RatFunc K) := TauCeti.IsFunctionField.ratFunc K
  have hex : IsIntegrallyClosedIn K K⟮h⟯ := htrans.isIntegrallyClosedIn_adjoin
  have hex' : IsIntegrallyClosedIn K (RatFunc K) := TauCeti.isIntegrallyClosedIn_ratFunc
  have hhur := TauCeti.hurwitz_genus_formula_geometricDegree hF hF' hex hex'
  let e := RatFunc.algEquivOfTranscendental h htrans
  have hgenus_adjoin : TauCeti.genus K K⟮h⟯ = 0 := by
    rw [TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl K) e.toRingEquiv (fun c ↦ e.commutes c),
      TauCeti.genus_ratFunc K]
  rw [TauCeti.genus_ratFunc K, hgenus_adjoin, TauCeti.geometricDegree_eq_finrank,
    finrank_adjoin_eq_ratDeg] at hhur
  omega

/-- Riemann–Hurwitz contribution of short orbits (`2d - 2` bound). -/
theorem sum_shortOrbitsFin_sub_card_le [Fintype K] [DecidableEq K] (h : RatFunc K)
    [IsGalois K⟮h⟯ (RatFunc K)] :
    ∑ O ∈ shortOrbitsFin h, (ratDeg h - O.card) ≤ 2 * ratDeg h - 2 := by
  classical
  have hh := ne_C_of_isGalois h
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  have htrans : Transcendental K h := transcendental_of_ratDeg_pos (ratDeg_pos_iff_ne_C.mpr hh)
  let hF : TauCeti.IsFunctionField K K⟮h⟯ := htrans.isFunctionField_adjoin
  let D : TauCeti.Divisor K (RatFunc K) := TauCeti.Divisor.tameDifferent K (RatFunc K) hF
  have hD_nonneg : 0 ≤ D := TauCeti.Divisor.tameDifferent_nonneg K (RatFunc K) hF
  have hdeg_le : TauCeti.Divisor.degree D ≤ 2 * (ratDeg h : ℤ) - 2 := by
    calc
      TauCeti.Divisor.degree D ≤ TauCeti.Divisor.degree
          (TauCeti.Divisor.different K (RatFunc K) hF) :=
        TauCeti.Divisor.degree_le_of_le
          (TauCeti.Divisor.tameDifferent_le_different K (RatFunc K) hF)
      _ = 2 * (ratDeg h : ℤ) - 2 := degree_different_adjoin_eq h
  let S : Finset (TauCeti.Place K (RatFunc K)) :=
    (shortOrbitsFin h).biUnion fun O ↦ O.image (placeP1 K)
  have hS_le : ∑ P' ∈ S, D.coeff P' * P'.degree ≤ TauCeti.Divisor.degree D := by
    rw [TauCeti.Divisor.degree_eq_sum_support]
    have hsplit : ∑ P' ∈ S ∩ D.support, D.coeff P' * P'.degree =
        ∑ P' ∈ S, D.coeff P' * P'.degree := by
      refine Finset.sum_subset Finset.inter_subset_left fun P' _ hnot ↦ ?_
      have hnot_supp : P' ∉ D.support := fun hs ↦ hnot (Finset.mem_inter.mpr ⟨‹_›, hs⟩)
      have hcoeff0 : D P' = 0 := Finsupp.notMem_support_iff.mp hnot_supp
      change D.coeff P' * P'.degree = 0
      rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff, hcoeff0, zero_mul]
    rw [← hsplit]
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun P' _ _ ↦ ?_
    exact mul_nonneg (TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nonneg hD_nonneg P')
      (Int.natCast_nonneg _)
  have hdisj : (shortOrbitsFin h : Set (Finset (Option K))).PairwiseDisjoint
      (fun O ↦ O.image (placeP1 K)) := by
    intro O₁ hO₁ O₂ hO₂ hne
    have hd := orbitsFin_pairwiseDisjoint h
      (mem_shortOrbitsFin_iff.mp (Finset.mem_coe.mp hO₁)).1
      (mem_shortOrbitsFin_iff.mp (Finset.mem_coe.mp hO₂)).1 hne
    dsimp only [Function.onFun, id_eq] at hd ⊢
    rw [Finset.disjoint_left] at hd ⊢
    rintro P' hP₁ hP₂
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hP₁
    obtain ⟨b₂, hb₂, hb_eq⟩ := Finset.mem_image.mp hP₂
    rw [placeP1_injective K hb_eq] at hb₂
    exact hd hb₁ hb₂
  have hS_eval : ∑ P' ∈ S, D.coeff P' * P'.degree =
      ∑ O ∈ shortOrbitsFin h, ((ratDeg h : ℤ) - O.card) := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun O hO ↦ ?_
    rw [Finset.sum_image fun b₁ _ b₂ _ hb ↦ placeP1_injective K hb]
    have hOorb := (mem_shortOrbitsFin_iff.mp hO).1
    obtain ⟨a, rfl⟩ := mem_orbitsFin_iff.mp hOorb
    have hmul_a := card_placeOrbitFin_mul_ramificationIdx_eq h a
    have hpos_card : 0 < (placeOrbitFin h a).card := (placeOrbitFin_nonempty h a).card_pos
    have hterm : ∀ b ∈ placeOrbitFin h a,
        D.coeff (placeP1 K b) * (placeP1 K b).degree =
          (TauCeti.Place.ramificationIdx K⟮h⟯ (placeP1 K a) : ℤ) - 1 := by
      intro b hb
      have heq_orb : placeOrbitFin h a = placeOrbitFin h b := (placeOrbitFin_eq_iff h a b).mpr hb
      have hmul_b := card_placeOrbitFin_mul_ramificationIdx_eq h b
      rw [← heq_orb, ← hmul_a] at hmul_b
      have he_eq : TauCeti.Place.ramificationIdx K⟮h⟯ (placeP1 K b) =
          TauCeti.Place.ramificationIdx K⟮h⟯ (placeP1 K a) :=
        Nat.eq_of_mul_eq_mul_left hpos_card hmul_b
      rw [placeP1_degree, Nat.cast_one, mul_one]
      change (TauCeti.Divisor.tameDifferent K (RatFunc K) hF).coeff (placeP1 K b) = _
      rw [TauCeti.Divisor.coeff_tameDifferent, he_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hmul_z : ((placeOrbitFin h a).card : ℤ) *
        TauCeti.Place.ramificationIdx K⟮h⟯ (placeP1 K a) = ratDeg h := by
      exact_mod_cast hmul_a
    linarith
  have hsum_z : ∑ O ∈ shortOrbitsFin h, ((ratDeg h : ℤ) - O.card) ≤ 2 * (ratDeg h : ℤ) - 2 :=
    hS_eval.symm.trans_le (hS_le.trans hdeg_le)
  have hpos_d : 1 ≤ ratDeg h := ratDeg_pos_of_isGalois h
  have hcast : ((∑ O ∈ shortOrbitsFin h, (ratDeg h - O.card) : ℕ) : ℤ) =
      ∑ O ∈ shortOrbitsFin h, ((ratDeg h : ℤ) - O.card) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun O hO ↦ ?_
    have hlt := (mem_shortOrbitsFin_iff.mp hO).2
    omega
  omega

/-- Under a Galois extension `K(x) / K(h)`, there are at most three short orbits of
`Gal(K(x) / K(h))` on `ℙ¹(K)`. -/
theorem card_shortOrbitsFin_le_three [Fintype K] [DecidableEq K] (h : RatFunc K)
    [IsGalois K⟮h⟯ (RatFunc K)] :
    (shortOrbitsFin h).card ≤ 3 := by
  have hpos_d : 0 < ratDeg h := ratDeg_pos_of_isGalois h
  have hmul_le : (shortOrbitsFin h).card * ratDeg h ≤ 2 * (2 * ratDeg h - 2) := by
    calc
      (shortOrbitsFin h).card * ratDeg h = ∑ _O ∈ shortOrbitsFin h, ratDeg h := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ O ∈ shortOrbitsFin h, 2 * (ratDeg h - O.card) := by
        refine Finset.sum_le_sum fun O hO ↦ ?_
        have h2 := two_mul_card_le_of_mem_shortOrbitsFin h hO
        have hlt := (mem_shortOrbitsFin_iff.mp hO).2
        omega
      _ = 2 * ∑ O ∈ shortOrbitsFin h, (ratDeg h - O.card) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (2 * ratDeg h - 2) := Nat.mul_le_mul_left 2 (sum_shortOrbitsFin_sub_card_le h)
  have hlt4 : (shortOrbitsFin h).card * ratDeg h < 4 * ratDeg h := by omega
  have hlt : (shortOrbitsFin h).card < 4 := (Nat.mul_lt_mul_right hpos_d).mp hlt4
  omega

private lemma ceil_div_eq_of_mul {m d : ℕ} (hd : 0 < d) :
    Nat.ceil (((m * d : ℕ) : ℚ) / d) = m := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ hd0, Nat.ceil_natCast]

private lemma ceil_div_eq_succ_of_lt_of_le {n m d : ℕ} (hd : 0 < d)
    (hlt : m * d < n) (hle : n ≤ (m + 1) * d) :
    Nat.ceil ((n : ℚ) / d) = m + 1 := by
  have hdpos : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero m), Nat.succ_sub_one, Nat.succ_eq_add_one,
    lt_div_iff₀ hdpos, div_le_iff₀ hdpos]
  exact ⟨by exact_mod_cast hlt, by exact_mod_cast hle⟩

private lemma ceil_div_eq_add_pred_div {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    Nat.ceil ((n : ℚ) / d) = (n + d - 1) / d := by
  set k := (n + d - 1) / d
  have hk_pos : 1 ≤ k := Nat.div_pos (by omega) hd
  have hle1 : k * d ≤ n + d - 1 := Nat.div_mul_le_self (n + d - 1) d
  have hlt2 : n + d - 1 < (k + 1) * d := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ (n + d - 1) hd
  have hlt : (k - 1) * d < n := by
    have : (k - 1) * d + d = k * d := by
      rw [← add_one_mul, Nat.sub_add_cancel hk_pos]
    omega
  have hle : n ≤ (k - 1 + 1) * d := by
    rw [Nat.sub_add_cancel hk_pos]
    rw [add_one_mul] at hlt2
    omega
  rw [ceil_div_eq_succ_of_lt_of_le hd hlt hle, Nat.sub_add_cancel hk_pos]

private lemma sum_card_short_add_long [Fintype K] [DecidableEq K] (h : RatFunc K)
    [IsGalois K⟮h⟯ (RatFunc K)] :
    Fintype.card K + 1 =
      (∑ O ∈ shortOrbitsFin h, O.card) + (longOrbitsFin h).card * ratDeg h := by
  rw [← sum_card_orbitsFin h, ← shortOrbitsFin_union_longOrbitsFin h,
    Finset.sum_union (disjoint_shortOrbitsFin_longOrbitsFin h)]
  congr 1
  have hlong : ∑ O ∈ longOrbitsFin h, O.card = ∑ _O ∈ longOrbitsFin h, ratDeg h :=
    Finset.sum_congr rfl fun O hO ↦ (mem_longOrbitsFin_iff.mp hO).2
  rw [hlong, Finset.sum_const, smul_eq_mul]

/-- Under a Galois extension `K(x) / K(h)`, the total number of orbits is `⌈(q + 1) / deg h⌉`
when there are `0` or `1` short orbits, and `⌈(q + 1) / deg h⌉ + 1` when there are `2` or `3`
short orbits. -/
theorem card_orbitsFin_eq [Fintype K] [DecidableEq K] (h : RatFunc K)
    [IsGalois K⟮h⟯ (RatFunc K)] :
    (orbitsFin h).card =
      if (shortOrbitsFin h).card ≤ 1 then Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h)
      else Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h) + 1 := by
  have hpos_d : 0 < ratDeg h := ratDeg_pos_of_isGalois h
  set k := (shortOrbitsFin h).card
  set m := (longOrbitsFin h).card
  have htot : (orbitsFin h).card = k + m := (card_shortOrbitsFin_add_card_longOrbitsFin h).symm
  have hpart : Fintype.card K + 1 = (∑ O ∈ shortOrbitsFin h, O.card) + m * ratDeg h :=
    sum_card_short_add_long h
  have hk3 : k ≤ 3 := card_shortOrbitsFin_le_three h
  rcases le_or_gt k 1 with hk1 | hk2
  · simp only [hk1, ↓reduceIte]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have hshort_empty : shortOrbitsFin h = ∅ := Finset.card_eq_zero.mp hk0
      rw [hshort_empty, Finset.sum_empty, zero_add] at hpart
      rw [htot, hk0, zero_add]
      have hcast : ((Fintype.card K + 1 : ℚ) / ratDeg h) = ((m * ratDeg h : ℕ) : ℚ) / ratDeg h := by
        simpa [Nat.cast_add, Nat.cast_one] using congrArg (fun x : ℕ ↦ (x : ℚ) / ratDeg h) hpart
      rw [hcast, ceil_div_eq_of_mul hpos_d]
    · have hk_eq1 : k = 1 := by omega
      obtain ⟨O₁, hO₁⟩ := Finset.card_eq_one.mp hk_eq1
      have hO₁mem : O₁ ∈ shortOrbitsFin h := by rw [hO₁]; exact Finset.mem_singleton_self O₁
      have hO₁pos : 0 < O₁.card := card_orbit_pos (mem_shortOrbitsFin_iff.mp hO₁mem).1
      have hO₁lt : O₁.card < ratDeg h := (mem_shortOrbitsFin_iff.mp hO₁mem).2
      rw [hO₁, Finset.sum_singleton] at hpart
      have hlt : m * ratDeg h < Fintype.card K + 1 := by omega
      have hle : Fintype.card K + 1 ≤ (m + 1) * ratDeg h := by
        rw [add_one_mul]
        omega
      have hceil : Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h) = m + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using ceil_div_eq_succ_of_lt_of_le hpos_d hlt hle
      rw [htot, hk_eq1, hceil, add_comm]
  · simp only [not_le.mpr hk2, ↓reduceIte]
    have hk23 : k = 2 ∨ k = 3 := by omega
    rcases hk23 with hk2 | hk3'
    · obtain ⟨O₁, O₂, hne, hO⟩ := Finset.card_eq_two.mp hk2
      have hO₁mem : O₁ ∈ shortOrbitsFin h := by rw [hO]; simp
      have hO₂mem : O₂ ∈ shortOrbitsFin h := by rw [hO]; simp
      have hO₁pos : 0 < O₁.card := card_orbit_pos (mem_shortOrbitsFin_iff.mp hO₁mem).1
      have hO₂pos : 0 < O₂.card := card_orbit_pos (mem_shortOrbitsFin_iff.mp hO₂mem).1
      have hO₁2 : 2 * O₁.card ≤ ratDeg h := two_mul_card_le_of_mem_shortOrbitsFin h hO₁mem
      have hO₂2 : 2 * O₂.card ≤ ratDeg h := two_mul_card_le_of_mem_shortOrbitsFin h hO₂mem
      rw [hO, Finset.sum_pair hne] at hpart
      have hlt : m * ratDeg h < Fintype.card K + 1 := by omega
      have hle : Fintype.card K + 1 ≤ (m + 1) * ratDeg h := by
        rw [add_one_mul]
        omega
      have hceil : Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h) = m + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using ceil_div_eq_succ_of_lt_of_le hpos_d hlt hle
      rw [htot, hk2, hceil]
      omega
    · have hsum_add : (∑ O ∈ shortOrbitsFin h, O.card) +
          ∑ O ∈ shortOrbitsFin h, (ratDeg h - O.card) = k * ratDeg h := by
        rw [← Finset.sum_add_distrib]
        calc
          ∑ O ∈ shortOrbitsFin h, (O.card + (ratDeg h - O.card)) =
              ∑ _O ∈ shortOrbitsFin h, ratDeg h := by
            refine Finset.sum_congr rfl fun O hO ↦ ?_
            have hlt := (mem_shortOrbitsFin_iff.mp hO).2
            omega
          _ = k * ratDeg h := by rw [Finset.sum_const, smul_eq_mul]
      have hsub_le := sum_shortOrbitsFin_sub_card_le h
      have hsum_low : ratDeg h + 2 ≤ ∑ O ∈ shortOrbitsFin h, O.card := by
        have : k * ratDeg h = 3 * ratDeg h := by rw [hk3']
        omega
      have hsum_up : 2 * ∑ O ∈ shortOrbitsFin h, O.card ≤ 3 * ratDeg h := by
        calc
          2 * ∑ O ∈ shortOrbitsFin h, O.card = ∑ O ∈ shortOrbitsFin h, 2 * O.card :=
            Finset.mul_sum _ _ _
          _ ≤ ∑ _O ∈ shortOrbitsFin h, ratDeg h :=
            Finset.sum_le_sum fun O hO ↦ two_mul_card_le_of_mem_shortOrbitsFin h hO
          _ = 3 * ratDeg h := by
            rw [Finset.sum_const, smul_eq_mul]
            change k * ratDeg h = _
            rw [hk3']
      have hlt : (m + 1) * ratDeg h < Fintype.card K + 1 := by
        rw [add_one_mul]
        omega
      have hle : Fintype.card K + 1 ≤ (m + 2) * ratDeg h := by
        have hm2 : (m + 2) * ratDeg h = 2 * ratDeg h + m * ratDeg h := by ring
        rw [hm2]
        omega
      have hceil : Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h) = m + 2 := by
        simpa [Nat.cast_add, Nat.cast_one] using ceil_div_eq_succ_of_lt_of_le hpos_d hlt hle
      rw [htot, hk3', hceil]
      omega

/-- Pure natural-number ceiling-division form of `card_orbitsFin_eq`. -/
theorem card_orbitsFin_eq_natDiv [Fintype K] [DecidableEq K] (h : RatFunc K)
    [IsGalois K⟮h⟯ (RatFunc K)] :
    (orbitsFin h).card =
      if (shortOrbitsFin h).card ≤ 1 then
        (Fintype.card K + 1 + ratDeg h - 1) / ratDeg h
      else
        (Fintype.card K + 1 + ratDeg h - 1) / ratDeg h + 1 := by
  have hceil := ceil_div_eq_add_pred_div (n := Fintype.card K + 1) (Nat.succ_pos _)
    (ratDeg_pos_of_isGalois h)
  have hq := card_orbitsFin_eq h
  have hceil' : Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h) =
      (Fintype.card K + 1 + ratDeg h - 1) / ratDeg h := by
    simpa [Nat.cast_add, Nat.cast_one] using hceil
  rw [hq, hceil']

end ThreeShort

section Good3AndBound

variable {K : Type*} [Field K]

/-- In a Galois extension `K(x) / K(h)`, `T¹_split(h)` is in bijection with the long orbits. -/
theorem card_tSplitOneFin_eq_card_longOrbitsFin [Fintype K] [DecidableEq K] (h : RatFunc K)
    [IsGalois K⟮h⟯ (RatFunc K)] :
    (tSplitOneFin h).card = (longOrbitsFin h).card := by
  have hpos_d : 0 < ratDeg h := ratDeg_pos_of_isGalois h
  have himg : (tSplitOneFin h).image (ratFiberFin h) = longOrbitsFin h := by
    ext O
    simp only [Finset.mem_image, mem_longOrbitsFin_iff, mem_orbitsFin_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [mem_tSplitOneFin_iff] at hc
      have hne : (ratFiberFin h c).Nonempty := Finset.card_pos.mp (hc.symm ▸ hpos_d)
      obtain ⟨a, ha⟩ := hne
      have heval : ratEval h a = c := mem_ratFiberFin_iff.mp ha
      rw [← heval, ← placeOrbitFin_eq_ratFiberFin h a]
      refine ⟨⟨a, rfl⟩, ?_⟩
      rw [placeOrbitFin_eq_ratFiberFin h a, heval, hc]
    · rintro ⟨⟨a, rfl⟩, hcard⟩
      refine ⟨ratEval h a, ?_, (placeOrbitFin_eq_ratFiberFin h a).symm⟩
      rw [mem_tSplitOneFin_iff, ← placeOrbitFin_eq_ratFiberFin h a]
      exact hcard
  have hinj : Set.InjOn (ratFiberFin h) (tSplitOneFin h) := by
    intro c₁ hc₁ c₂ hc₂ heq
    rw [Finset.mem_coe, mem_tSplitOneFin_iff] at hc₁
    have hne : (ratFiberFin h c₁).Nonempty := Finset.card_pos.mp (hc₁.symm ▸ hpos_d)
    obtain ⟨a, ha⟩ := hne
    have ha₂ : a ∈ ratFiberFin h c₂ := heq ▸ ha
    have he₁ : ratEval h a = c₁ := mem_ratFiberFin_iff.mp ha
    have he₂ : ratEval h a = c₂ := mem_ratFiberFin_iff.mp ha₂
    exact he₁.symm.trans he₂
  rw [← himg, Finset.card_image_of_injOn hinj]

/-- In a Galois extension `K(x) / K(h)`, `# T¹_split(h)` equals the number of long orbits. -/
theorem ncard_tSplitOne_eq_card_longOrbitsFin [Fintype K] [DecidableEq K] (h : RatFunc K)
    [IsGalois K⟮h⟯ (RatFunc K)] :
    (tSplitOne h).ncard = (longOrbitsFin h).card := by
  rw [ncard_tSplitOne_eq_card_tSplitOneFin, card_tSplitOneFin_eq_card_longOrbitsFin h]

/-- When `V_s = 0` in a Galois extension `K(x) / K(h)`, `deg h ∣ q + 1` and
`# T¹_split(h) = (q + 1) / deg h`. -/
theorem ncard_tSplitOne_eq_div_of_card_shortOrbitsFin_eq_zero [Fintype K] [DecidableEq K]
    (h : RatFunc K) [IsGalois K⟮h⟯ (RatFunc K)] (h0 : (shortOrbitsFin h).card = 0) :
    ratDeg h ∣ Fintype.card K + 1 ∧
      (tSplitOne h).ncard = (Fintype.card K + 1) / ratDeg h := by
  have hpos_d : 0 < ratDeg h := ratDeg_pos_of_isGalois h
  have hshort_empty : shortOrbitsFin h = ∅ := Finset.card_eq_zero.mp h0
  have hsum : Fintype.card K + 1 = (longOrbitsFin h).card * ratDeg h := by
    have hpart := sum_card_short_add_long h
    rwa [hshort_empty, Finset.sum_empty, zero_add] at hpart
  refine ⟨⟨(longOrbitsFin h).card, by rw [hsum, mul_comm]⟩, ?_⟩
  rw [ncard_tSplitOne_eq_card_longOrbitsFin h, hsum, Nat.mul_div_cancel _ hpos_d]

/-- When `V_s ∈ {1, 2}` in a Galois extension `K(x) / K(h)`,
`# T¹_split(h) = ⌈(q + 1) / deg h⌉ - 1`. -/
theorem ncard_tSplitOne_eq_ceil_sub_one_of_card_shortOrbitsFin_eq_one_or_two
    [Fintype K] [DecidableEq K] (h : RatFunc K) [IsGalois K⟮h⟯ (RatFunc K)]
    (h12 : (shortOrbitsFin h).card = 1 ∨ (shortOrbitsFin h).card = 2) :
    (tSplitOne h).ncard = Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h) - 1 := by
  have htot := card_orbitsFin_eq h
  have hadd := card_shortOrbitsFin_add_card_longOrbitsFin h
  rw [ncard_tSplitOne_eq_card_longOrbitsFin h]
  rcases h12 with h1 | h2
  · simp only [show (shortOrbitsFin h).card ≤ 1 by omega, ↓reduceIte] at htot
    omega
  · simp only [show ¬ (shortOrbitsFin h).card ≤ 1 by omega, ↓reduceIte] at htot
    omega

/-- When `V_s = 3` in a Galois extension `K(x) / K(h)`,
`# T¹_split(h) = ⌈(q + 1) / deg h⌉ - 2`. -/
theorem ncard_tSplitOne_eq_ceil_sub_two_of_card_shortOrbitsFin_eq_three
    [Fintype K] [DecidableEq K] (h : RatFunc K) [IsGalois K⟮h⟯ (RatFunc K)]
    (h3 : (shortOrbitsFin h).card = 3) :
    (tSplitOne h).ncard = Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h) - 2 := by
  have htot := card_orbitsFin_eq h
  have hadd := card_shortOrbitsFin_add_card_longOrbitsFin h
  simp only [show ¬ (shortOrbitsFin h).card ≤ 1 by omega, ↓reduceIte] at htot
  rw [ncard_tSplitOne_eq_card_longOrbitsFin h]
  omega

/-- Exact piecewise formula for `# T¹_split(h)` when `K(x) / K(h)` is Galois. -/
theorem ncard_tSplitOne_eq_piecewise [Fintype K] [DecidableEq K] (h : RatFunc K)
    [IsGalois K⟮h⟯ (RatFunc K)] :
    (tSplitOne h).ncard =
      if (shortOrbitsFin h).card = 0 then (Fintype.card K + 1) / ratDeg h
      else if (shortOrbitsFin h).card ≤ 2 then
        Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h) - 1
      else Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h) - 2 := by
  have hk := card_shortOrbitsFin_le_three h
  split_ifs with h0 h12
  · exact (ncard_tSplitOne_eq_div_of_card_shortOrbitsFin_eq_zero h h0).2
  · exact ncard_tSplitOne_eq_ceil_sub_one_of_card_shortOrbitsFin_eq_one_or_two h (by omega)
  · exact ncard_tSplitOne_eq_ceil_sub_two_of_card_shortOrbitsFin_eq_three h (by omega)

/-- General upper bound `# T¹_split(h) ≤ (q + 1) / deg h` for any non-constant rational function
over a finite field. -/
theorem ncard_tSplitOne_le_div_of_ne_C [Fintype K] [DecidableEq K] (h : RatFunc K)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) :
    (tSplitOne h).ncard ≤ (Fintype.card K + 1) / ratDeg h := by
  have hpos_d : 0 < ratDeg h := ratDeg_pos_iff_ne_C.mpr hh
  have hdisj : (tSplitOneFin h : Set (Option K)).PairwiseDisjoint (ratFiberFin h) := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    apply hne
    have he₁ : ratEval h a = b₁ := mem_ratFiberFin_iff.mp ha₁
    have he₂ : ratEval h a = b₂ := mem_ratFiberFin_iff.mp ha₂
    exact he₁.symm.trans he₂
  have hmul : (tSplitOneFin h).card * ratDeg h ≤ Fintype.card K + 1 := by
    calc
      (tSplitOneFin h).card * ratDeg h = ∑ _b ∈ tSplitOneFin h, ratDeg h := by
        rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ b ∈ tSplitOneFin h, (ratFiberFin h b).card := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        exact (mem_tSplitOneFin_iff.mp hb).symm
      _ = ((tSplitOneFin h).biUnion (ratFiberFin h)).card :=
        (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Option K)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card K + 1 := by rw [Finset.card_univ, Fintype.card_option]
  rw [ncard_tSplitOne_eq_card_tSplitOneFin]
  exact (Nat.le_div_iff_mul_le hpos_d).mpr hmul

/-- In the Galois case, `# T¹_split(h) ≤ ⌊(q + 1) / deg h⌋`. -/
theorem ncard_tSplitOne_le_floor_div [Fintype K] [DecidableEq K] (h : RatFunc K)
    [IsGalois K⟮h⟯ (RatFunc K)] :
    (tSplitOne h).ncard ≤ Nat.floor ((Fintype.card K + 1 : ℚ) / ratDeg h) := by
  have hfl : Nat.floor ((Fintype.card K + 1 : ℚ) / ratDeg h) =
      (Fintype.card K + 1) / ratDeg h := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Rat.natFloor_natCast_div_natCast (Fintype.card K + 1) (ratDeg h)
  rw [hfl]
  exact ncard_tSplitOne_le_div_of_ne_C h (ne_C_of_isGalois h)

/-- When `d ∤ n`, `⌊n / d⌋ = ⌈n / d⌉ - 1`. -/
theorem natFloor_div_eq_natCeil_div_sub_one_of_not_dvd {n d : ℕ} (hd : 0 < d) (hndvd : ¬ d ∣ n) :
    Nat.floor ((n : ℚ) / d) = Nat.ceil ((n : ℚ) / d) - 1 := by
  have hfl : Nat.floor ((n : ℚ) / d) = n / d := Rat.natFloor_natCast_div_natCast n d
  have hrem : 0 < n % d := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
  have hlt : (n / d) * d < n := by
    have hdiv := Nat.div_add_mod n d
    rw [mul_comm]
    omega
  have hle : n ≤ (n / d + 1) * d := by
    have hdiv := Nat.div_add_mod n d
    have hmod_lt : n % d < d := Nat.mod_lt n hd
    have : (n / d + 1) * d = d * (n / d) + d := by ring
    omega
  rw [hfl, ceil_div_eq_succ_of_lt_of_le hd hlt hle, Nat.add_sub_cancel]

/-- When `deg h ∤ q + 1` in a Galois extension `K(x) / K(h)`, the upper bound `⌊(q + 1) / deg h⌋`
is achieved iff there are one or two short orbits. -/
theorem ncard_tSplitOne_eq_floor_div_iff_of_not_dvd [Fintype K] [DecidableEq K] (h : RatFunc K)
    [IsGalois K⟮h⟯ (RatFunc K)] (hndvd : ¬ ratDeg h ∣ Fintype.card K + 1) :
    (tSplitOne h).ncard = Nat.floor ((Fintype.card K + 1 : ℚ) / ratDeg h) ↔
      (shortOrbitsFin h).card = 1 ∨ (shortOrbitsFin h).card = 2 := by
  have hpos_d : 0 < ratDeg h := ratDeg_pos_of_isGalois h
  have hfl : Nat.floor ((Fintype.card K + 1 : ℚ) / ratDeg h) =
      Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h) - 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      natFloor_div_eq_natCeil_div_sub_one_of_not_dvd hpos_d hndvd
  have hne0 : (shortOrbitsFin h).card ≠ 0 := fun h0 ↦
    hndvd (ncard_tSplitOne_eq_div_of_card_shortOrbitsFin_eq_zero h h0).1
  have hk3 := card_shortOrbitsFin_le_three h
  rw [hfl]
  constructor
  · intro heq
    by_contra hnot
    have hk_eq3 : (shortOrbitsFin h).card = 3 := by omega
    have h3 := ncard_tSplitOne_eq_ceil_sub_two_of_card_shortOrbitsFin_eq_three h hk_eq3
    have hceil2 : 2 ≤ Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h) := by
      have htot := card_orbitsFin_eq h
      have hadd := card_shortOrbitsFin_add_card_longOrbitsFin h
      have hnot1 : ¬ (shortOrbitsFin h).card ≤ 1 := by omega
      simp only [hnot1, ↓reduceIte] at htot
      omega
    omega
  · intro h12
    exact ncard_tSplitOne_eq_ceil_sub_one_of_card_shortOrbitsFin_eq_one_or_two h h12

/-- When `deg h ∣ q + 1` in a Galois extension `K(x) / K(h)`, the upper bound `⌊(q + 1) / deg h⌋`
is achieved iff there are zero short orbits. -/
theorem ncard_tSplitOne_eq_floor_div_iff_of_dvd [Fintype K] [DecidableEq K] (h : RatFunc K)
    [IsGalois K⟮h⟯ (RatFunc K)] (hdvd : ratDeg h ∣ Fintype.card K + 1) :
    (tSplitOne h).ncard = Nat.floor ((Fintype.card K + 1 : ℚ) / ratDeg h) ↔
      (shortOrbitsFin h).card = 0 := by
  have hpos_d : 0 < ratDeg h := ratDeg_pos_of_isGalois h
  obtain ⟨m, hm⟩ := hdvd
  have hm_eq : Fintype.card K + 1 = m * ratDeg h := by rw [hm, mul_comm]
  have hfl : Nat.floor ((Fintype.card K + 1 : ℚ) / ratDeg h) = m := by
    have h1 : (Fintype.card K + 1) / ratDeg h = m := by
      rw [hm_eq, Nat.mul_div_cancel _ hpos_d]
    simpa [Nat.cast_add, Nat.cast_one, h1] using
      Rat.natFloor_natCast_div_natCast (Fintype.card K + 1) (ratDeg h)
  have hceil : Nat.ceil ((Fintype.card K + 1 : ℚ) / ratDeg h) = m := by
    have hcast : ((Fintype.card K + 1 : ℚ) / ratDeg h) = ((m * ratDeg h : ℕ) : ℚ) / ratDeg h := by
      rw [← hm_eq]
      push_cast
      rfl
    rw [hcast, ceil_div_eq_of_mul hpos_d]
  have hm_pos : 1 ≤ m := by
    by_contra! hm0
    have : m = 0 := by omega
    rw [this, zero_mul] at hm_eq
    omega
  rw [hfl]
  constructor
  · intro heq
    have hk3 := card_shortOrbitsFin_le_three h
    by_contra hk0
    have hne1 : (shortOrbitsFin h).card ≠ 1 := by
      intro h1
      obtain ⟨O₁, hO₁⟩ := Finset.card_eq_one.mp h1
      have hO₁mem : O₁ ∈ shortOrbitsFin h := by rw [hO₁]; exact Finset.mem_singleton_self O₁
      have hO₁pos : 0 < O₁.card := card_orbit_pos (mem_shortOrbitsFin_iff.mp hO₁mem).1
      have hO₁lt : O₁.card < ratDeg h := (mem_shortOrbitsFin_iff.mp hO₁mem).2
      have hpart : Fintype.card K + 1 = O₁.card + (longOrbitsFin h).card * ratDeg h := by
        have hsum := sum_card_short_add_long h
        rwa [hO₁, Finset.sum_singleton] at hsum
      have hdvd_sum : ratDeg h ∣ O₁.card + (longOrbitsFin h).card * ratDeg h :=
        hpart ▸ ⟨m, hm⟩
      have hdvdO : ratDeg h ∣ O₁.card :=
        (Nat.dvd_add_left (dvd_mul_left (ratDeg h) (longOrbitsFin h).card)).mp hdvd_sum
      exact absurd (Nat.le_of_dvd hO₁pos hdvdO) (by omega)
    rcases (by omega : (shortOrbitsFin h).card = 2 ∨ (shortOrbitsFin h).card = 3) with h2 | h3
    · have hc2 := ncard_tSplitOne_eq_ceil_sub_one_of_card_shortOrbitsFin_eq_one_or_two h (Or.inr h2)
      rw [heq, hceil] at hc2
      omega
    · have hc3 := ncard_tSplitOne_eq_ceil_sub_two_of_card_shortOrbitsFin_eq_three h h3
      rw [heq, hceil] at hc3
      omega
  · intro h0
    rw [(ncard_tSplitOne_eq_div_of_card_shortOrbitsFin_eq_zero h h0).2,
      hm_eq, Nat.mul_div_cancel _ hpos_d]

end Good3AndBound

end Papers.arxiv_2605_11465
