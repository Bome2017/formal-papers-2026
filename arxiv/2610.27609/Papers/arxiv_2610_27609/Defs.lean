module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, Han Mao Kiah,
"Big Secrets Small Shares: Revisiting Secure Multi-Party Computation",
arXiv:2610.27609 (v1), https://arxiv.org/abs/2610.27609.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Core Definitions for Small-Shares MPC (`arXiv:2610.27609`)

Core types, canonical polynomial representatives, finite-tape probability distributions via
Mathlib's `PMF`, circuit and protocol randomness structures, and adversary joint-view types for
Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, and Han Mao Kiah,
*Big Secrets Small Shares: Revisiting Secure Multi-Party Computation* (`arXiv:2610.27609v1`,
`itw_bsss.tex`).

## Main declarations
* **Extension field & canonical representative (Section II.A, Eq. 1)**: `polyRep`, `polyRepEquiv`,
  `adjoinRootEquivFinFun`, `fintypeDegreeLT` (scoped), `fintypeAdjoinRoot`, `card_adjoinRoot`,
  `card_parties_lt_card_base`.
* **Uniform discrete distributions & perfect simulation security (Section II.A, Eq. 2)**:
  `uniformPMF`, `uniformFibreCard`, `IdenticallyDistributed`, `identicallyDistributed_def`,
  `identicallyDistributed_iff_fibreCard`, `restrictInput`, `restrictOwnedInputs`,
  `IsPerfectlySimulatable`, `IsPerfectlySimulatableOwned`.
* **Circuit, preprocessing, and online protocol data types (Sections IV–V)**:
  `evalAffineComb`, `AffineCombination`, `GeneralizedMultGate`, `trailingAffineGate`,
  `StraightLineCircuit`, `MatchedSharingPair`, `MultGateStepRandomness`, `CircuitRandomness`,
  `ValidMatchedPairTape`, `ValidGateTape`, `ValidCircuitTape`, `PreprocTape`, `OnlineTape`,
  `FullProtocolTape`, `ProtocolGateTranscript`, `FullProtocolJointView`.
-/

@[expose] public section

namespace Papers.arxiv_2610_27609

open Polynomial Finset
open scoped ENNReal

/-! ### 1. Extension Field & Canonical Polynomial Representative (Section II.A, Eq. 1) -/

section PolyRepCommRing
variable {B : Type*} [CommRing B]

/-- Scoped `Fintype` instance on `Polynomial.degreeLT B m` over a finite base ring `B`. -/
@[instance_reducible]
noncomputable scoped instance fintypeDegreeLT [Fintype B] (m : ℕ) :
    Fintype (Polynomial.degreeLT B m) :=
  Fintype.ofEquiv (Fin m → B) (Polynomial.degreeLTEquiv B m).symm.toEquiv

/-- The canonical low-degree polynomial representative $\tilde{a}(X) \in B[X]$ of an element
$a \in B[X]/(F(X))$ (`AdjoinRoot F`), defined via `AdjoinRoot.modByMonicHom` when $F$ is monic. -/
noncomputable def polyRep (F : Polynomial B) (a : AdjoinRoot F) : Polynomial B := by
  classical exact if hF : F.Monic then AdjoinRoot.modByMonicHom hF a else 0

lemma polyRep_def {F : Polynomial B} (hF : F.Monic) (a : AdjoinRoot F) :
    polyRep F a = AdjoinRoot.modByMonicHom hF a := by
  classical unfold polyRep; split_ifs; rfl

@[simp, grind =] lemma polyRep_zero (F : Polynomial B) : polyRep F 0 = 0 := by
  classical unfold polyRep; split_ifs with hF
  · exact map_zero (AdjoinRoot.modByMonicHom hF)
  · rfl

@[simp, grind =] lemma polyRep_add (F : Polynomial B) (a b : AdjoinRoot F) :
    polyRep F (a + b) = polyRep F a + polyRep F b := by
  classical unfold polyRep; split_ifs with hF
  · exact map_add (AdjoinRoot.modByMonicHom hF) a b
  · simp

@[simp, grind =] lemma polyRep_neg (F : Polynomial B) (a : AdjoinRoot F) :
    polyRep F (-a) = -polyRep F a := by
  classical unfold polyRep; split_ifs with hF
  · exact map_neg (AdjoinRoot.modByMonicHom hF) a
  · simp

@[simp, grind =] lemma polyRep_sub (F : Polynomial B) (a b : AdjoinRoot F) :
    polyRep F (a - b) = polyRep F a - polyRep F b := by
  classical unfold polyRep; split_ifs with hF
  · exact map_sub (AdjoinRoot.modByMonicHom hF) a b
  · simp

@[simp, grind =] lemma polyRep_smul (F : Polynomial B) (c : B) (a : AdjoinRoot F) :
    polyRep F (c • a) = c • polyRep F a := by
  classical unfold polyRep; split_ifs with hF
  · exact map_smul (AdjoinRoot.modByMonicHom hF) c a
  · simp

/-- The $B$-linear map sending $a \in \mathrm{AdjoinRoot}\; F$ to `polyRep F a`. -/
noncomputable def polyRepLinearMap (F : Polynomial B) : AdjoinRoot F →ₗ[B] Polynomial B where
  toFun := polyRep F
  map_add' := polyRep_add F
  map_smul' := polyRep_smul F

@[simp, grind =] lemma polyRepLinearMap_apply (F : Polynomial B) (a : AdjoinRoot F) :
    polyRepLinearMap F a = polyRep F a := rfl

@[simp, grind =] lemma polyRep_sum {ι : Type*} (F : Polynomial B) (s : Finset ι)
    (f : ι → AdjoinRoot F) : polyRep F (∑ i ∈ s, f i) = ∑ i ∈ s, polyRep F (f i) :=
  map_sum (polyRepLinearMap F) f s

lemma polyRep_mk {F : Polynomial B} (hF : F.Monic) (p : Polynomial B) :
    polyRep F (AdjoinRoot.mk F p) = p %ₘ F := by
  rw [polyRep_def hF, AdjoinRoot.modByMonicHom_mk]

@[simp, grind =] lemma mk_polyRep {F : Polynomial B} (hF : F.Monic) (a : AdjoinRoot F) :
    AdjoinRoot.mk F (polyRep F a) = a := by
  rw [polyRep_def hF]; exact AdjoinRoot.mk_leftInverse hF a

end PolyRepCommRing

section PolyRepNontrivial
variable {B : Type*} [CommRing B] [Nontrivial B]

/-- The degree of $\tilde{a}(X)$ is strictly less than $e = \deg F$. -/
lemma degree_polyRep_lt {F : Polynomial B} {e : ℕ} (hF : F.Monic) (hF_deg : F.natDegree = e)
    (a : AdjoinRoot F) : (polyRep F a).degree < e := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [polyRep_mk hF]
  have hdeg : F.degree = e := by rw [degree_eq_natDegree hF.ne_zero, hF_deg]
  rw [← hdeg]; exact degree_modByMonic_lt p hF

lemma polyRep_mem_degreeLT {F : Polynomial B} {e : ℕ} (hF : F.Monic) (hF_deg : F.natDegree = e)
    (a : AdjoinRoot F) : polyRep F a ∈ Polynomial.degreeLT B e :=
  Polynomial.mem_degreeLT.mpr (degree_polyRep_lt hF hF_deg a)

lemma natDegree_polyRep_lt {F : Polynomial B} {e : ℕ} (hF : F.Monic) (hF_deg : F.natDegree = e)
    (he : 0 < e) (a : AdjoinRoot F) : (polyRep F a).natDegree < e := by
  by_cases h0 : polyRep F a = 0
  · simpa [h0] using he
  · have hlt := degree_polyRep_lt hF hF_deg a
    rw [Polynomial.degree_eq_natDegree h0] at hlt; exact_mod_cast hlt

lemma natDegree_polyRep_le {F : Polynomial B} {e : ℕ} (hF : F.Monic) (hF_deg : F.natDegree = e)
    (a : AdjoinRoot F) : (polyRep F a).natDegree ≤ e - 1 := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have hlt := degree_polyRep_lt hF hF_deg a
    by_cases h0 : polyRep F a = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hlt
      exact absurd hlt (not_lt_of_ge (by exact_mod_cast Nat.zero_le _))
  · have hlt := natDegree_polyRep_lt hF hF_deg he a; omega

lemma polyRep_coeff_eq_zero {F : Polynomial B} {e : ℕ} (hF : F.Monic) (hF_deg : F.natDegree = e)
    (a : AdjoinRoot F) {k : ℕ} (hk : e ≤ k) : (polyRep F a).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_degree_lt
    ((degree_polyRep_lt hF hF_deg a).trans_le (by exact_mod_cast hk))

lemma polyRep_mk_of_degree_lt {F : Polynomial B} {e : ℕ} (hF : F.Monic) (hF_deg : F.natDegree = e)
    {p : Polynomial B} (hp : p.degree < e) : polyRep F (AdjoinRoot.mk F p) = p := by
  rw [polyRep_mk hF, Polynomial.modByMonic_eq_self_iff hF,
    Polynomial.degree_eq_natDegree hF.ne_zero, hF_deg]
  exact hp

/-- Uniqueness of the low-degree polynomial representative (Eq. 1). -/
theorem polyRep_unique {F : Polynomial B} {e : ℕ} (hF : F.Monic) (hF_deg : F.natDegree = e)
    (a : AdjoinRoot F) {p : Polynomial B} (hp_deg : p.degree < e)
    (hp_mk : AdjoinRoot.mk F p = a) : p = polyRep F a := by
  rw [← hp_mk, polyRep_mk_of_degree_lt hF hF_deg hp_deg]

/-- Explicit expansion $\tilde{a}(X) = \sum_{j=0}^{e-1} a_j X^j$ (Eq. 1). -/
theorem polyRep_eq_sum_monomial {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (a : AdjoinRoot F) :
    polyRep F a =
      ∑ j ∈ Finset.range e, Polynomial.C ((polyRep F a).coeff j) * Polynomial.X ^ j := by
  ext k; rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact polyRep_coeff_eq_zero hF hF_deg a (not_lt.mp hk)

/-- Explicit power-basis expansion $a = \sum_{j=0}^{e-1} a_j \omega^j$ in `AdjoinRoot F` (Eq. 1). -/
theorem eq_sum_coeff_polyRep_root_pow {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (a : AdjoinRoot F) :
    a = ∑ j ∈ Finset.range e,
      AdjoinRoot.of F ((polyRep F a).coeff j) * (AdjoinRoot.root F) ^ j := by
  conv_lhs => rw [← mk_polyRep hF a, polyRep_eq_sum_monomial hF hF_deg a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

/-- The $B$-linear equivalence between `AdjoinRoot F` and `Polynomial.degreeLT B e`. -/
noncomputable def polyRepEquiv {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) : AdjoinRoot F ≃ₗ[B] Polynomial.degreeLT B e where
  toFun a := ⟨polyRep F a, polyRep_mem_degreeLT hF hF_deg a⟩
  map_add' a b := Subtype.ext (polyRep_add F a b)
  map_smul' c a := Subtype.ext (polyRep_smul F c a)
  invFun p := AdjoinRoot.mk F p.1
  left_inv a := mk_polyRep hF a
  right_inv p := Subtype.ext (polyRep_mk_of_degree_lt hF hF_deg (Polynomial.mem_degreeLT.mp p.2))

@[simp, grind =] lemma polyRepEquiv_apply {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (a : AdjoinRoot F) :
    (polyRepEquiv hF hF_deg a : Polynomial B) = polyRep F a := rfl

@[simp, grind =] lemma polyRepEquiv_symm_apply {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (p : Polynomial.degreeLT B e) :
    (polyRepEquiv hF hF_deg).symm p = AdjoinRoot.mk F p.1 := rfl

/-- The $B$-linear equivalence between `AdjoinRoot F` and `Fin e → B`. -/
noncomputable def adjoinRootEquivFinFun {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) : AdjoinRoot F ≃ₗ[B] (Fin e → B) :=
  (polyRepEquiv hF hF_deg).trans (Polynomial.degreeLTEquiv B e)

@[simp, grind =] lemma adjoinRootEquivFinFun_apply {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (a : AdjoinRoot F) (i : Fin e) :
    adjoinRootEquivFinFun hF hF_deg a i = (polyRep F a).coeff i := rfl

/-- Canonical `Fintype` structure on `AdjoinRoot F` over a finite base ring $B$. -/
@[instance_reducible]
noncomputable def fintypeAdjoinRoot [Fintype B] {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) : Fintype (AdjoinRoot F) :=
  Fintype.ofEquiv (Fin e → B) (adjoinRootEquivFinFun hF hF_deg).symm.toEquiv

/-- The cardinality of `AdjoinRoot F` over a finite base ring $B$ is $|B|^e$. -/
theorem card_adjoinRoot [Fintype B] {F : Polynomial B} {e : ℕ} [Fintype (AdjoinRoot F)]
    (hF : F.Monic) (hF_deg : F.natDegree = e) :
    Fintype.card (AdjoinRoot F) = Fintype.card B ^ e := by
  rw [Fintype.card_congr (adjoinRootEquivFinFun hF hF_deg).toEquiv, Fintype.card_fun,
    Fintype.card_fin]

end PolyRepNontrivial

/-! ### 2. Parties, Uniform `PMF` Distributions, and Perfect Simulation Security (Eq. 2) -/

section PartiesAndSecurityModel

/-- Assigning $n$ parties distinct nonzero points $\alpha_i \in B \setminus \{0\}$ requires
$n < |B|$. -/
theorem card_parties_lt_card_base {B : Type*} [Zero B] [Fintype B] {n : ℕ}
    (α : Fin n → B) (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) :
    n < Fintype.card B := by
  classical
  have hcard : (Finset.univ.image α).card = n := by
    rw [Finset.card_image_of_injective _ hα_inj, Finset.card_fin]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hsub (Finset.mem_univ (0 : B)))
  exact hα_ne i hi

/-- The uniform probability mass function `PMF Ω` on a finite nonempty tape space `Ω`. -/
noncomputable def uniformPMF (Ω : Type*) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ ↦ ((Fintype.card Ω : ℝ≥0∞))⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

@[simp] lemma uniformPMF_apply (Ω : Type*) [Fintype Ω] [Nonempty Ω] (ω : Ω) :
    uniformPMF Ω ω = ((Fintype.card Ω : ℝ≥0∞))⁻¹ :=
  PMF.ofFintype_apply _ _

/-- The fibre cardinality $|\{\omega \in \Omega \mid X(\omega) = v\}|$ over a finite tape space. -/
noncomputable def uniformFibreCard {Ω V : Type*} [Fintype Ω] (X : Ω → V) (v : V) : ℕ := by
  classical exact (Finset.univ.filter fun ω ↦ X ω = v).card

lemma uniformFibreCard_def {Ω V : Type*} [Fintype Ω] [DecidableEq V] (X : Ω → V) (v : V) :
    uniformFibreCard X v = (Finset.univ.filter fun ω ↦ X ω = v).card := by
  classical unfold uniformFibreCard; congr

/-- Evaluating the pushforward `(uniformPMF Ω).map X` at `v` equals
`(uniformFibreCard X v : ℝ≥0∞) / (Fintype.card Ω : ℝ≥0∞)`. -/
theorem uniformPMF_map_apply {Ω V : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → V) (v : V) :
    ((uniformPMF Ω).map X) v = (uniformFibreCard X v : ℝ≥0∞) / (Fintype.card Ω : ℝ≥0∞) := by
  classical
  rw [PMF.map_apply, tsum_fintype, uniformFibreCard_def, div_eq_mul_inv]
  simp only [uniformPMF_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter fun ω ↦ v = X ω) = (Finset.univ.filter fun ω ↦ X ω = v) := by
    ext ω; simp [eq_comm]
  rw [hfilt]

/-- If $\phi : \Omega_1 \simeq \Omega_2$ satisfies $Y \circ \phi = X$, then $X$ and $Y$ have equal
fibre cardinalities. -/
theorem uniformFibreCard_eq_of_equiv {Ω₁ Ω₂ V : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (X : Ω₁ → V) (Y : Ω₂ → V) (ϕ : Ω₁ ≃ Ω₂) (hϕ : ∀ ω, Y (ϕ ω) = X ω) (v : V) :
    uniformFibreCard X v = uniformFibreCard Y v := by
  classical
  unfold uniformFibreCard
  refine Finset.card_bij (fun ω _ ↦ ϕ ω) ?_ (fun _ _ _ _ h ↦ ϕ.injective h) ?_
  · intro ω hω; rw [Finset.mem_filter] at hω ⊢; exact ⟨Finset.mem_univ _, (hϕ ω).trans hω.2⟩
  · intro ω₂ hω₂; rw [Finset.mem_filter] at hω₂
    refine ⟨ϕ.symm ω₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ϕ.apply_symm_apply ω₂⟩
    rw [← hϕ (ϕ.symm ω₂), ϕ.apply_symm_apply]; exact hω₂.2

/-- Every outcome $v \in V$ of a bijection $e : \Omega \simeq V$ has fibre cardinality $1$. -/
theorem uniformFibreCard_equiv {Ω V : Type*} [Fintype Ω] (e : Ω ≃ V) (v : V) :
    uniformFibreCard e v = 1 := by
  classical
  unfold uniformFibreCard
  have hfilter : (Finset.univ.filter fun ω ↦ e ω = v) = {e.symm v} := by
    ext ω; simp [e.eq_symm_apply]
  rw [hfilter, Finset.card_singleton]

/-- Pushing forward `uniformPMF Ω` along an equivalence `e : Ω ≃ V` yields `uniformPMF V`. -/
theorem uniformPMF_map_equiv {Ω V : Type*} [Fintype Ω] [Nonempty Ω] [Fintype V] [Nonempty V]
    (e : Ω ≃ V) : (uniformPMF Ω).map e = uniformPMF V := by
  ext v
  rw [uniformPMF_map_apply, uniformFibreCard_equiv e v, uniformPMF_apply,
    Fintype.card_congr e, Nat.cast_one, one_div]

/-- Two random variables $X : \Omega_1 \to V$ and $Y : \Omega_2 \to V$ over finite nonempty
uniform tape spaces are identically distributed ($X \equiv Y$, Eq. 2) if their pushforward
probability mass functions agree: `(uniformPMF Ω₁).map X = (uniformPMF Ω₂).map Y`. -/
def IdenticallyDistributed {Ω₁ Ω₂ V : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    [Fintype Ω₂] [Nonempty Ω₂] (X : Ω₁ → V) (Y : Ω₂ → V) : Prop :=
  (uniformPMF Ω₁).map X = (uniformPMF Ω₂).map Y

lemma identicallyDistributed_def {Ω₁ Ω₂ V : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    [Fintype Ω₂] [Nonempty Ω₂] (X : Ω₁ → V) (Y : Ω₂ → V) :
    IdenticallyDistributed X Y ↔ (uniformPMF Ω₁).map X = (uniformPMF Ω₂).map Y :=
  Iff.rfl

/-- Characterization of `IdenticallyDistributed` via cross-multiplied fibre cardinalities. -/
theorem identicallyDistributed_iff_fibreCard {Ω₁ Ω₂ V : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    [Fintype Ω₂] [Nonempty Ω₂] (X : Ω₁ → V) (Y : Ω₂ → V) :
    IdenticallyDistributed X Y ↔
      ∀ v : V, uniformFibreCard X v * Fintype.card Ω₂ = uniformFibreCard Y v * Fintype.card Ω₁ := by
  have hc1 : (Fintype.card Ω₁ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc2 : (Fintype.card Ω₂ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht1 : (Fintype.card Ω₁ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have ht2 : (Fintype.card Ω₂ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [IdenticallyDistributed, PMF.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [uniformPMF_map_apply, uniformPMF_map_apply]
  constructor
  · intro h
    have hmul :
        ((uniformFibreCard X v : ℝ≥0∞) / (Fintype.card Ω₁ : ℝ≥0∞)) *
          ((Fintype.card Ω₁ : ℝ≥0∞) * (Fintype.card Ω₂ : ℝ≥0∞)) =
        ((uniformFibreCard Y v : ℝ≥0∞) / (Fintype.card Ω₂ : ℝ≥0∞)) *
          ((Fintype.card Ω₁ : ℝ≥0∞) * (Fintype.card Ω₂ : ℝ≥0∞)) := by rw [h]
    rw [div_eq_mul_inv, mul_assoc, ← mul_assoc ((Fintype.card Ω₁ : ℝ≥0∞))⁻¹,
      ENNReal.inv_mul_cancel hc1 ht1, one_mul,
      div_eq_mul_inv, mul_comm (Fintype.card Ω₁ : ℝ≥0∞) (Fintype.card Ω₂ : ℝ≥0∞),
      mul_assoc, ← mul_assoc ((Fintype.card Ω₂ : ℝ≥0∞))⁻¹,
      ENNReal.inv_mul_cancel hc2 ht2, one_mul] at hmul
    exact_mod_cast hmul
  · intro h
    have hcast :
        (uniformFibreCard X v : ℝ≥0∞) * (Fintype.card Ω₂ : ℝ≥0∞) =
        (uniformFibreCard Y v : ℝ≥0∞) * (Fintype.card Ω₁ : ℝ≥0∞) := by exact_mod_cast h
    have hmul := congr_arg
      (fun z : ℝ≥0∞ ↦ z * (((Fintype.card Ω₁ : ℝ≥0∞))⁻¹ * ((Fintype.card Ω₂ : ℝ≥0∞))⁻¹)) hcast
    rw [mul_comm ((Fintype.card Ω₁ : ℝ≥0∞))⁻¹ ((Fintype.card Ω₂ : ℝ≥0∞))⁻¹,
      mul_assoc (uniformFibreCard X v : ℝ≥0∞),
      ← mul_assoc (Fintype.card Ω₂ : ℝ≥0∞),
      ENNReal.mul_inv_cancel hc2 ht2, one_mul, ← div_eq_mul_inv] at hmul
    rw [mul_comm ((Fintype.card Ω₂ : ℝ≥0∞))⁻¹ ((Fintype.card Ω₁ : ℝ≥0∞))⁻¹,
      mul_assoc (uniformFibreCard Y v : ℝ≥0∞),
      ← mul_assoc (Fintype.card Ω₁ : ℝ≥0∞),
      ENNReal.mul_inv_cancel hc1 ht1, one_mul, ← div_eq_mul_inv] at hmul
    exact hmul

lemma identicallyDistributed_refl {Ω V : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → V) : IdenticallyDistributed X X := rfl

lemma IdenticallyDistributed.symm {Ω₁ Ω₂ V : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    [Fintype Ω₂] [Nonempty Ω₂] {X : Ω₁ → V} {Y : Ω₂ → V} (h : IdenticallyDistributed X Y) :
    IdenticallyDistributed Y X := Eq.symm h

/-- A tape bijection $\phi : \Omega_1 \simeq \Omega_2$ with $Y \circ \phi = X$ implies
`IdenticallyDistributed X Y`. -/
theorem identicallyDistributed_of_equiv {Ω₁ Ω₂ V : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    [Fintype Ω₂] [Nonempty Ω₂] (X : Ω₁ → V) (Y : Ω₂ → V) (ϕ : Ω₁ ≃ Ω₂)
    (hϕ : ∀ ω, Y (ϕ ω) = X ω) : IdenticallyDistributed X Y := by
  rw [identicallyDistributed_iff_fibreCard]
  intro v; rw [uniformFibreCard_eq_of_equiv X Y ϕ hϕ v, Fintype.card_congr ϕ]

/-- Restriction $\boldsymbol{x}_T = (x_i)_{i \in T}$ of a per-party input vector to
$T \subseteq [n]$. -/
def restrictInput {n : ℕ} {α : Type*} (T : Finset (Fin n)) (x : Fin n → α) : T → α :=
  fun i ↦ x i.1

@[simp, grind =] lemma restrictInput_apply {n : ℕ} {α : Type*} (T : Finset (Fin n))
    (x : Fin n → α) (i : T) : restrictInput T x i = x i.1 := rfl

/-- Restriction of an arbitrary $\ell_I$-wire circuit input vector to all inputs owned by corrupted
parties in $T \subseteq [n]$. -/
def restrictOwnedInputs {n ℓ_I : ℕ} {α : Type*} (owner : Fin ℓ_I → Fin n) (T : Finset (Fin n))
    (inputs : Fin ℓ_I → α) : {i : Fin ℓ_I // owner i ∈ T} → α :=
  fun i ↦ inputs i.1

@[simp, grind =] lemma restrictOwnedInputs_apply {n ℓ_I : ℕ} {α : Type*}
    (owner : Fin ℓ_I → Fin n) (T : Finset (Fin n)) (inputs : Fin ℓ_I → α)
    (i : {i : Fin ℓ_I // owner i ∈ T}) : restrictOwnedInputs owner T inputs i = inputs i.1 := rfl

/-- Perfect simulation security against at most $c$ static semi-honest corruptions for per-party
inputs $\boldsymbol{x} \in \mathbb{F}^n$ (Section II.A, Eq. 2). -/
def IsPerfectlySimulatable {n : ℕ} {FOut Out : Type*} {ΩSim ΩReal : Finset (Fin n) → Type*}
    [∀ T, Fintype (ΩSim T)] [∀ T, Nonempty (ΩSim T)]
    [∀ T, Fintype (ΩReal T)] [∀ T, Nonempty (ΩReal T)]
    {View : Finset (Fin n) → Type*} (c : ℕ) (C : (Fin n → FOut) → Out)
    (sim : (T : Finset (Fin n)) → (T → FOut) → Out → ΩSim T → View T)
    (realView : (T : Finset (Fin n)) → (Fin n → FOut) → ΩReal T → View T) : Prop :=
  ∀ (T : Finset (Fin n)), T.card ≤ c → ∀ (x : Fin n → FOut),
    IdenticallyDistributed (sim T (restrictInput T x) (C x)) (realView T x)

/-- Perfect simulation security against at most $c$ static semi-honest corruptions for circuits
with $\ell_I$ inputs assigned to parties via `owner : Fin ℓ_I → Fin n` (Sections II.A & IV.C). -/
def IsPerfectlySimulatableOwned {n ℓ_I : ℕ} {FOut Out : Type*}
    {ΩSim ΩReal : Finset (Fin n) → Type*}
    [∀ T, Fintype (ΩSim T)] [∀ T, Nonempty (ΩSim T)]
    [∀ T, Fintype (ΩReal T)] [∀ T, Nonempty (ΩReal T)]
    {View : Finset (Fin n) → Type*} (c : ℕ) (owner : Fin ℓ_I → Fin n)
    (C : (Fin ℓ_I → FOut) → Out)
    (sim : (T : Finset (Fin n)) → ({i : Fin ℓ_I // owner i ∈ T} → FOut) → Out → ΩSim T → View T)
    (realView : (T : Finset (Fin n)) → (Fin ℓ_I → FOut) → ΩReal T → View T) : Prop :=
  ∀ (T : Finset (Fin n)), T.card ≤ c → ∀ (inputs : Fin ℓ_I → FOut),
    IdenticallyDistributed (sim T (restrictOwnedInputs owner T inputs) (C inputs))
      (realView T inputs)

/-- Tape bijections coupling simulated and real views establish `IsPerfectlySimulatable`. -/
theorem isPerfectlySimulatable_of_fibre_equiv {n : ℕ} {FOut Out : Type*}
    {ΩSim ΩReal : Finset (Fin n) → Type*}
    [∀ T, Fintype (ΩSim T)] [∀ T, Nonempty (ΩSim T)]
    [∀ T, Fintype (ΩReal T)] [∀ T, Nonempty (ΩReal T)]
    {View : Finset (Fin n) → Type*} (c : ℕ) (C : (Fin n → FOut) → Out)
    (sim : (T : Finset (Fin n)) → (T → FOut) → Out → ΩSim T → View T)
    (realView : (T : Finset (Fin n)) → (Fin n → FOut) → ΩReal T → View T)
    (h_couple : ∀ (T : Finset (Fin n)), T.card ≤ c → ∀ (x : Fin n → FOut),
      ∃ ϕ : ΩSim T ≃ ΩReal T, ∀ ω, realView T x (ϕ ω) = sim T (restrictInput T x) (C x) ω) :
    IsPerfectlySimulatable c C sim realView := by
  intro T hT x; obtain ⟨ϕ, hϕ⟩ := h_couple T hT x
  exact identicallyDistributed_of_equiv _ _ ϕ hϕ

/-- Tape bijections establish `IsPerfectlySimulatableOwned`. -/
theorem isPerfectlySimulatableOwned_of_fibre_equiv {n ℓ_I : ℕ} {FOut Out : Type*}
    {ΩSim ΩReal : Finset (Fin n) → Type*}
    [∀ T, Fintype (ΩSim T)] [∀ T, Nonempty (ΩSim T)]
    [∀ T, Fintype (ΩReal T)] [∀ T, Nonempty (ΩReal T)]
    {View : Finset (Fin n) → Type*} (c : ℕ) (owner : Fin ℓ_I → Fin n)
    (C : (Fin ℓ_I → FOut) → Out)
    (sim : (T : Finset (Fin n)) → ({i : Fin ℓ_I // owner i ∈ T} → FOut) → Out → ΩSim T → View T)
    (realView : (T : Finset (Fin n)) → (Fin ℓ_I → FOut) → ΩReal T → View T)
    (h_couple : ∀ (T : Finset (Fin n)), T.card ≤ c → ∀ (inputs : Fin ℓ_I → FOut),
      ∃ ϕ : ΩSim T ≃ ΩReal T,
        ∀ ω, realView T inputs (ϕ ω) = sim T (restrictOwnedInputs owner T inputs) (C inputs) ω) :
    IsPerfectlySimulatableOwned c owner C sim realView := by
  intro T hT inputs; obtain ⟨ϕ, hϕ⟩ := h_couple T hT inputs
  exact identicallyDistributed_of_equiv _ _ ϕ hϕ

end PartiesAndSecurityModel

/-! ### 3. Circuit, Protocol Randomness, and Joint-View Structures (Sections IV–V) -/

section ProtocolStructures
variable {B : Type*} [CommRing B]

/-- Plaintext evaluation of an $\mathbb{F}$-affine combination $s + \sum_{j \in S} s_j a_j$ over a
wire set $W$ (Section IV.A, Eq. 7, ). -/
noncomputable def evalAffineComb {F : Polynomial B} {W : Type*} (s : AdjoinRoot F) (S : Finset W)
    (coeff : W → AdjoinRoot F) (val : W → AdjoinRoot F) : AdjoinRoot F :=
  s + ∑ j ∈ S, coeff j * val j

lemma evalAffineComb_def {F : Polynomial B} {W : Type*} (s : AdjoinRoot F) (S : Finset W)
    (coeff : W → AdjoinRoot F) (val : W → AdjoinRoot F) :
    evalAffineComb s S coeff val = s + ∑ j ∈ S, coeff j * val j := rfl

@[simp, grind =] lemma evalAffineComb_empty {F : Polynomial B} {W : Type*} (s : AdjoinRoot F)
    (coeff : W → AdjoinRoot F) (val : W → AdjoinRoot F) :
    evalAffineComb s ∅ coeff val = s := by
  simp [evalAffineComb]

/-- An $\mathbb{F}$-affine combination $s + \sum_{j \in S} s_j a_j$ over a wire set $W$
(Section IV.A, Eq. 7). -/
structure AffineCombination (F : Polynomial B) (W : Type*) where
  /-- The constant term $s \in \mathbb{F}$. -/
  const : AdjoinRoot F
  /-- The finite wire support $S \subseteq W$. -/
  support : Finset W
  /-- The scalar coefficients $s_j \in \mathbb{F}$ for $j \in W$. -/
  coeff : W → AdjoinRoot F

/-- Plaintext evaluation of an `AffineCombination` on wire values `val : W → AdjoinRoot F`. -/
noncomputable def AffineCombination.eval {F : Polynomial B} {W : Type*}
    (comb : AffineCombination F W) (val : W → AdjoinRoot F) : AdjoinRoot F :=
  evalAffineComb comb.const comb.support comb.coeff val

@[simp, grind =] lemma AffineCombination.eval_apply {F : Polynomial B} {W : Type*}
    (comb : AffineCombination F W) (val : W → AdjoinRoot F) :
    comb.eval val = evalAffineComb comb.const comb.support comb.coeff val := rfl

/-- A generalized multiplication gate computing $A B$ where
$A = s + \sum_{j \in S} s_j a_j$ and $B = t + \sum_{k \in R} t_k b_k$
(Section IV.A, Eq. 7, ). -/
structure GeneralizedMultGate (F : Polynomial B) (W : Type*) where
  /-- Constant term $s \in \mathbb{F}$ of the left affine input $A$. -/
  s : AdjoinRoot F
  /-- Finite support $S \subseteq W$ of the left affine input $A$. -/
  S : Finset W
  /-- Scalar coefficients $s_j \in \mathbb{F}$ of the left affine input $A$. -/
  sCoeff : W → AdjoinRoot F
  /-- Constant term $t \in \mathbb{F}$ of the right affine input $B$. -/
  t : AdjoinRoot F
  /-- Finite support $R \subseteq W$ of the right affine input $B$. -/
  R : Finset W
  /-- Scalar coefficients $t_k \in \mathbb{F}$ of the right affine input $B$. -/
  tCoeff : W → AdjoinRoot F

/-- The left `AffineCombination` $A = s + \sum_{j \in S} s_j a_j$ of a `GeneralizedMultGate`. -/
def GeneralizedMultGate.leftComb {F : Polynomial B} {W : Type*}
    (g : GeneralizedMultGate F W) : AffineCombination F W :=
  ⟨g.s, g.S, g.sCoeff⟩

/-- The right `AffineCombination` $B = t + \sum_{k \in R} t_k b_k$ of a `GeneralizedMultGate`. -/
def GeneralizedMultGate.rightComb {F : Polynomial B} {W : Type*}
    (g : GeneralizedMultGate F W) : AffineCombination F W :=
  ⟨g.t, g.R, g.tCoeff⟩

/-- Left affine evaluation $A = s + \sum_{j \in S} s_j a_j$ of a `GeneralizedMultGate`. -/
noncomputable def GeneralizedMultGate.evalLeft {F : Polynomial B} {W : Type*}
    (g : GeneralizedMultGate F W) (val : W → AdjoinRoot F) : AdjoinRoot F :=
  evalAffineComb g.s g.S g.sCoeff val

/-- Right affine evaluation $B = t + \sum_{k \in R} t_k b_k$ of a `GeneralizedMultGate`. -/
noncomputable def GeneralizedMultGate.evalRight {F : Polynomial B} {W : Type*}
    (g : GeneralizedMultGate F W) (val : W → AdjoinRoot F) : AdjoinRoot F :=
  evalAffineComb g.t g.R g.tCoeff val

/-- Plaintext evaluation $A B$ of a `GeneralizedMultGate` (Eq. 7). -/
noncomputable def GeneralizedMultGate.eval {F : Polynomial B} {W : Type*}
    (g : GeneralizedMultGate F W) (val : W → AdjoinRoot F) : AdjoinRoot F :=
  g.evalLeft val * g.evalRight val

lemma GeneralizedMultGate.evalLeft_def {F : Polynomial B} {W : Type*}
    (g : GeneralizedMultGate F W) (val : W → AdjoinRoot F) :
    g.evalLeft val = evalAffineComb g.s g.S g.sCoeff val := rfl

lemma GeneralizedMultGate.evalRight_def {F : Polynomial B} {W : Type*}
    (g : GeneralizedMultGate F W) (val : W → AdjoinRoot F) :
    g.evalRight val = evalAffineComb g.t g.R g.tCoeff val := rfl

lemma GeneralizedMultGate.eval_def {F : Polynomial B} {W : Type*}
    (g : GeneralizedMultGate F W) (val : W → AdjoinRoot F) :
    g.eval val = g.evalLeft val * g.evalRight val := rfl

/-- Representation of a trailing affine combination $A = s + \sum_{j \in S} s_j a_j$ as a
generalized multiplication gate with $B = 1$ ($t = 1, R = \emptyset$, Section IV.A, line 212). -/
noncomputable def trailingAffineGate {F : Polynomial B} {W : Type*}
    (s : AdjoinRoot F) (S : Finset W) (coeff : W → AdjoinRoot F) :
    GeneralizedMultGate F W where
  s := s
  S := S
  sCoeff := coeff
  t := 1
  R := ∅
  tCoeff := fun _ ↦ 0

/-- A straight-line arithmetic circuit over $\mathbb{F} = \mathrm{AdjoinRoot}\; F$ with $\ell_I$
input wires, $\mathcal{C}$ generalized multiplication gates of the form (Eq. 7), and $\ell_O$
output wires (Section IV.A, lines 208–212). -/
structure StraightLineCircuit (F : Polynomial B) (ℓ_I C ℓ_O : ℕ) where
  /-- The $m$-th generalized multiplication gate ($m \in \mathrm{Fin}\; C$), taking affine
  combinations over prior wires `Fin (ℓ_I + m.1)`. -/
  gate : (m : Fin C) → GeneralizedMultGate F (Fin (ℓ_I + m.1))
  /-- The wire indices of the $\ell_O$ circuit outputs among `Fin (ℓ_I + C)`. -/
  outputWire : Fin ℓ_O → Fin (ℓ_I + C)

/-- Constructor for a `StraightLineCircuit` in which every circuit output wire is the output of one
of the $C$ generalized multiplication gates (Section IV.A, line 212). -/
def StraightLineCircuit.ofOutputGates {F : Polynomial B} {ℓ_I C ℓ_O : ℕ}
    (gate : (m : Fin C) → GeneralizedMultGate F (Fin (ℓ_I + m.1)))
    (outputGate : Fin ℓ_O → Fin C) : StraightLineCircuit F ℓ_I C ℓ_O where
  gate := gate
  outputWire o := ⟨ℓ_I + (outputGate o).1, by omega⟩

/-- Inductive plaintext evaluation of wire `w : Fin (ℓ_I + C)` in a `StraightLineCircuit`. -/
noncomputable def StraightLineCircuit.evalWire {F : Polynomial B} {ℓ_I C ℓ_O : ℕ}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (inputs : Fin ℓ_I → AdjoinRoot F)
    (w : Fin (ℓ_I + C)) : AdjoinRoot F :=
  if h : w.1 < ℓ_I then
    inputs ⟨w.1, h⟩
  else
    (ckt.gate ⟨w.1 - ℓ_I, by omega⟩).eval (fun u ↦
      ckt.evalWire inputs ⟨u.1, by omega⟩)
termination_by w.1
decreasing_by
  have hu : u.1 < ℓ_I + (w.1 - ℓ_I) := u.2
  omega

/-- Plaintext evaluation of an input wire $w < \ell_I$ equals the corresponding circuit input. -/
@[simp] theorem StraightLineCircuit.evalWire_of_lt {F : Polynomial B} {ℓ_I C ℓ_O : ℕ}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (inputs : Fin ℓ_I → AdjoinRoot F)
    (w : Fin (ℓ_I + C)) (h : w.1 < ℓ_I) :
    ckt.evalWire inputs w = inputs ⟨w.1, h⟩ := by
  unfold StraightLineCircuit.evalWire
  simp [h]

/-- Plaintext evaluation of a multiplication gate wire $w \ge \ell_I$. -/
theorem StraightLineCircuit.evalWire_of_ge {F : Polynomial B} {ℓ_I C ℓ_O : ℕ}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (inputs : Fin ℓ_I → AdjoinRoot F)
    (w : Fin (ℓ_I + C)) (h : ¬ w.1 < ℓ_I) :
    ckt.evalWire inputs w =
      (ckt.gate ⟨w.1 - ℓ_I, by omega⟩).eval (fun u : Fin (ℓ_I + (w.1 - ℓ_I)) ↦
        ckt.evalWire inputs ⟨u.1, by omega⟩) := by
  conv_lhs => unfold StraightLineCircuit.evalWire
  simp [h]

/-- Plaintext evaluation of the $o$-th output wire of a `StraightLineCircuit`. -/
noncomputable def StraightLineCircuit.evalOutput {F : Polynomial B} {ℓ_I C ℓ_O : ℕ}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (inputs : Fin ℓ_I → AdjoinRoot F)
    (o : Fin ℓ_O) : AdjoinRoot F :=
  ckt.evalWire inputs (ckt.outputWire o)

lemma StraightLineCircuit.evalOutput_def {F : Polynomial B} {ℓ_I C ℓ_O : ℕ}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (inputs : Fin ℓ_I → AdjoinRoot F)
    (o : Fin ℓ_O) :
    ckt.evalOutput inputs o = ckt.evalWire inputs (ckt.outputWire o) := rfl

/-- A preprocessed matched atomic-compact sharing pair $([r; d], \langle r; 2d \rangle)$ of a mask
$r \in \mathrm{AdjoinRoot}\; F$ (Section IV.B). -/
structure MatchedSharingPair (F : Polynomial B) where
  /-- The shared random mask $r \in \mathbb{F}$. -/
  r : AdjoinRoot F
  /-- The $d$-atomic sharing noise polynomial $z_r(X) \in B[X]$. -/
  z : Polynomial B
  /-- The $2d$-compact sharing low-degree quotient polynomial $\rho_r(X) \in B[X]$. -/
  ρ : Polynomial B
  /-- The $2d$-compact sharing high-degree noise polynomial $Z_r(X) \in B[X]$. -/
  Z : Polynomial B

/-- Degree validity condition for a `MatchedSharingPair`. -/
def MatchedSharingPair.Valid {F : Polynomial B} (pair : MatchedSharingPair F) (e d : ℕ) : Prop :=
  pair.z ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1) ∧
    pair.ρ ∈ Polynomial.degreeLT B (e - 1) ∧
    pair.Z ∈ Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)

/-- Per-gate randomness for evaluating a generalized multiplication gate in Section IV.C. -/
structure MultGateStepRandomness (F : Polynomial B) where
  /-- First preprocessed matched pair $([r_1; d], \langle r_1; 2d \rangle)$ masking $A$. -/
  pair₁ : MatchedSharingPair F
  /-- Second preprocessed matched pair $([r_2; d], \langle r_2; 2d \rangle)$ masking $B$. -/
  pair₂ : MatchedSharingPair F
  /-- Third preprocessed matched pair $([r_3; d], \langle r_3; 2d \rangle)$ masking $A B$. -/
  pair₃ : MatchedSharingPair F
  /-- Atomic noise polynomial $z_U$ sampled by $P_{\mathsf{king}}$ for $[U; d]$. -/
  zU : Polynomial B
  /-- Atomic noise polynomial $z_V$ sampled by $P_{\mathsf{king}}$ for $[V; d]$. -/
  zV : Polynomial B
  /-- Atomic noise polynomial $z_W$ sampled by $P_{\mathsf{king}}$ for $[W; d]$. -/
  zW : Polynomial B

/-- Degree validity condition for `MultGateStepRandomness`. -/
def MultGateStepRandomness.Valid {F : Polynomial B} (gr : MultGateStepRandomness F)
    (e d : ℕ) : Prop :=
  gr.pair₁.Valid e d ∧ gr.pair₂.Valid e d ∧ gr.pair₃.Valid e d ∧
    gr.zU ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1) ∧
    gr.zV ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1) ∧
    gr.zW ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1)

/-- Full online randomness for evaluating a `StraightLineCircuit F ℓ_I C ℓ_O`. -/
structure CircuitRandomness (F : Polynomial B) (ℓ_I C : ℕ) where
  /-- Atomic noise polynomials sampled by the input parties for the $\ell_I$ input wires. -/
  inputNoise : Fin ℓ_I → Polynomial B
  /-- Preprocessing pairs and $P_{\mathsf{king}}$ resharing noises for each of the $C$ gates. -/
  gateRand : Fin C → MultGateStepRandomness F

/-- Degree validity condition for `CircuitRandomness`. -/
def CircuitRandomness.Valid {F : Polynomial B} {ℓ_I C : ℕ}
    (rand : CircuitRandomness F ℓ_I C) (e d : ℕ) : Prop :=
  (∀ i : Fin ℓ_I, rand.inputNoise i ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1)) ∧
    (∀ m : Fin C, (rand.gateRand m).Valid e d)

/-- Finite tape representation of a valid $(d, 2d)$-bounded matched sharing pair. -/
abbrev ValidMatchedPairTape (F : Polynomial B) (e d : ℕ) : Type _ :=
  AdjoinRoot F × Polynomial.degreeLT B (d - (2 * e - 1) + 1) ×
    Polynomial.degreeLT B (e - 1) × Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)

/-- Convert a `ValidMatchedPairTape` to a `MatchedSharingPair`. -/
def ValidMatchedPairTape.toPair {F : Polynomial B} {e d : ℕ}
    (t : ValidMatchedPairTape F e d) : MatchedSharingPair F :=
  ⟨t.1, t.2.1.1, t.2.2.1.1, t.2.2.2.1⟩

lemma ValidMatchedPairTape.toPair_valid {F : Polynomial B} {e d : ℕ}
    (t : ValidMatchedPairTape F e d) : t.toPair.Valid e d :=
  ⟨t.2.1.2, t.2.2.1.2, t.2.2.2.2⟩

/-- Finite tape representation of valid per-gate randomness. -/
abbrev ValidGateTape (F : Polynomial B) (e d : ℕ) : Type _ :=
  ValidMatchedPairTape F e d × ValidMatchedPairTape F e d × ValidMatchedPairTape F e d ×
    Polynomial.degreeLT B (d - (2 * e - 1) + 1) ×
    Polynomial.degreeLT B (d - (2 * e - 1) + 1) ×
    Polynomial.degreeLT B (d - (2 * e - 1) + 1)

/-- Finite tape representation of valid circuit randomness (post-preprocessing). -/
abbrev ValidCircuitTape (F : Polynomial B) (e d ℓ_I C : ℕ) : Type _ :=
  (Fin ℓ_I → Polynomial.degreeLT B (d - (2 * e - 1) + 1)) × (Fin C → ValidGateTape F e d)

/-- Finite tape for $b$ preprocessing batches with $n$ dealers each sampling an independent
matched pair (Section IV.B). -/
abbrev PreprocTape (F : Polynomial B) (e d n b : ℕ) : Type _ :=
  Fin b → Fin n → ValidMatchedPairTape F e d

end ProtocolStructures

/-- Finite tape for the online phase: input sharing noises and king resharing noises
$(z_U, z_V, z_W)$ per gate (Section IV.C). -/
abbrev OnlineTape (B : Type*) [CommRing B] (e d ℓ_I C : ℕ) : Type _ :=
  (Fin ℓ_I → Polynomial.degreeLT B (d - (2 * e - 1) + 1)) ×
    (Fin C → Polynomial.degreeLT B (d - (2 * e - 1) + 1) ×
      Polynomial.degreeLT B (d - (2 * e - 1) + 1) ×
      Polynomial.degreeLT B (d - (2 * e - 1) + 1))

/-- Full two-phase protocol randomness tape: $b$ preprocessing batches plus online randomness. -/
abbrev FullProtocolTape {B : Type*} [CommRing B] (F : Polynomial B) (e d n b ℓ_I C : ℕ) : Type _ :=
  PreprocTape F e d n b × OnlineTape B e d ℓ_I C

section ProtocolViews

/-- Per-gate adversary transcript during online evaluation of a generalized multiplication gate,
recording coalition mask shares, all party messages sent to $P_{\mathsf{king}}$ in Steps 1 and 3,
all polynomials interpolated by $P_{\mathsf{king}}$, $P_{\mathsf{king}}$'s resharing noises, and
$P_{\mathsf{king}}$'s return shares in Steps 2 and 4 (Sections IV.C & V.A). -/
structure ProtocolGateTranscript {n : ℕ} (R : Type*) [CommRing R] (T : Finset (Fin n)) where
  /-- Coalition shares of the first matched pair. -/
  preprocShares₁ : (T → R) × (T → R)
  /-- Coalition shares of the second matched pair. -/
  preprocShares₂ : (T → R) × (T → R)
  /-- Coalition shares of the third matched pair. -/
  preprocShares₃ : (T → R) × (T → R)
  /-- Step 1 messages $(u_i)_{i=1}^n$ sent to $P_{\mathsf{king}}$. -/
  step1MsgU : Fin n → R
  /-- Step 1 messages $(v_i)_{i=1}^n$ sent to $P_{\mathsf{king}}$. -/
  step1MsgV : Fin n → R
  /-- First masked affine polynomial interpolated by $P_{\mathsf{king}}$. -/
  openedPolyU : Polynomial R
  /-- Second masked affine polynomial interpolated by $P_{\mathsf{king}}$. -/
  openedPolyV : Polynomial R
  /-- Step 2 king return shares $([U; d]_i)_{i=1}^n$ and $([V; d]_i)_{i=1}^n$. -/
  step2ReturnShares : (Fin n → R) × (Fin n → R)
  /-- Step 3 masked product messages $(w_i)_{i=1}^n$ sent to $P_{\mathsf{king}}$. -/
  step3MsgW : Fin n → R
  /-- Masked product polynomial interpolated by $P_{\mathsf{king}}$. -/
  openedPolyW : Polynomial R
  /-- Step 4 king return shares $([W; d]_i)_{i=1}^n$. -/
  step4ReturnShares : Fin n → R
  /-- King resharing noise polynomials $(z_U, z_V, z_W)$. -/
  kingNoises : Polynomial R × Polynomial R × Polynomial R

/-- Full two-phase adversary joint view $\mathsf{View}^\pi_T(\boldsymbol{x})$ for a corrupted
coalition $T \subseteq [n]$ (which may include $P_{\mathsf{king}}$), comprising corrupted dealers'
preprocessing randomness, all preprocessing share messages received by $T$, corrupted input
parties' internal randomness, coalition wire shares, full per-gate online transcripts, and full
output opening share vectors (Sections IV.B–C & V.A). -/
structure FullProtocolJointView {n : ℕ} {R : Type*} [CommRing R] (F : Polynomial R)
    (e d b ℓ_I C ℓ_O : ℕ) (owner : Fin ℓ_I → Fin n) (T : Finset (Fin n)) where
  /-- Corrupted dealers' internal preprocessing randomness in each of the $b$ batches. -/
  corruptedPreprocRand : Fin b → T → ValidMatchedPairTape F e d
  /-- Preprocessing messages $([\sigma_i; d]_j, \langle \sigma_i; 2d \rangle_j)$ received by each
  corrupted party $j \in T$ from every dealer $i \in [n]$ in each batch. -/
  preprocRecvMsgs : Fin b → Fin n → T → R × R
  /-- Corrupted input parties' internal atomic sharing noise polynomials. -/
  corruptedInputNoise : {i : Fin ℓ_I // owner i ∈ T} → Polynomial R
  /-- Coalition wire shares across all $\ell_I + \mathcal{C}$ wires. -/
  coalitionWireShares : Fin (ℓ_I + C) → T → R
  /-- Per-gate online transcripts (messages, king openings, king noises, return shares). -/
  gateTranscripts : Fin C → ProtocolGateTranscript R T
  /-- Full share vectors opened to $P_{\mathsf{king}}$ at the $\ell_O$ output wires. -/
  outputOpeningShares : Fin ℓ_O → Fin n → R

end ProtocolViews

end Papers.arxiv_2610_27609
