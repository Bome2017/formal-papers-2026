module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2609_17742.DiscreteConnection
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Hamiltonians and Periodic Solutions of Discrete Flat Connections

Formalizes Sections 3.8 (*Cyclotomic Hamiltonians*) and 3.9 (*Periodic solutions*) of
`arXiv:2609.17742v2` under standard Lean axioms:
- Bounded invertible operator lift `clmUnitToGL`, monodromy `clmAddMonodromy`, cyclotomic
  Hamiltonians `cyclotomicHamiltonian`, first-order scalar monodromies `rankOneLogMonodromyS` /
  `rankOneLogMonodromyX`, and cyclotomic BAE `SatisfiesCyclotomicBAE`.
- Pairwise commutativity (`cyclotomicHamiltonian_comm_on`), orbit invariance of log-monodromies,
  limiting flat sections (Theorem `\ref{thm sol00}`), Hamiltonian action
  (Theorem `\ref{thm i sol00}`), and eigensection/eigenvector corollaries (`\ref{cor eigen1}`,
  `\ref{cor eigen0}`).
- Master functions `IsAddMasterFunOn`, periodic sections `periodicSection`, Theorem `\ref{thm solJ}`
  (`\eqref{ilib}`, `\eqref{iliJ}`, `\eqref{ILIJ}`), and Corollary `\ref{thm i solJ}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_17742

public section

open Filter
open scoped BigOperators Topology

private lemma eq_on_jointOrbit_of_shift {r n : ℕ} {α : Type*} {a : ℂ}
    {D : Set ((Fin r → ℂ) × (Fin n → ℂ))} {f : (Fin r → ℂ) → (Fin n → ℂ) → α}
    (hD : IsJointAddShiftInvariant a D)
    (hfs : ∀ s x, (s, x) ∈ D → ∀ i : Fin r, f (addShift s i a) x = f s x)
    (hfx : ∀ s x, (s, x) ∈ D → ∀ m : Fin n, f s (addShift x m a) = f s x)
    {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D)
    (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) : f s1 x1 = f s0 x0 := by
  have hS : IsJointAddShiftInvariant a { p | p ∈ D ∧ f p.1 p.2 = f s0 x0 } := by
    rw [isJointAddShiftInvariant_iff]; rintro ⟨s, x⟩ ⟨hp, hfp⟩
    have hD' := (isJointAddShiftInvariant_iff a D).mp hD (s, x) hp
    refine ⟨fun i ↦ ⟨⟨(hD'.1 i).1, (hfs s x hp i).trans hfp⟩, ⟨(hD'.1 i).2, ?_⟩⟩,
      fun m ↦ ⟨⟨(hD'.2 m).1, (hfx s x hp m).trans hfp⟩, ⟨(hD'.2 m).2, ?_⟩⟩⟩
    · have h1 := hfs _ x (hD'.1 i).2 i
      rw [addShift_addShift_same, neg_add_cancel, addShift_zero] at h1; exact h1.symm.trans hfp
    · have h1 := hfx s _ (hD'.2 m).2 m
      rw [addShift_addShift_same, neg_add_cancel, addShift_zero] at h1; exact h1.symm.trans hfp
  exact (addJointOrbit_subset hS ⟨hp0, rfl⟩ hp1).2

private lemma mem_D_addShift_s_nat {r n : ℕ} {a : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
    (hD : IsJointAddShiftInvariant a D) {s : Fin r → ℂ} {x : Fin n → ℂ}
    (hp : (s, x) ∈ D) (l : Fin r) (t : ℕ) : (addShift s l ((t : ℂ) * a), x) ∈ D :=
  addJointOrbit_subset hD hp ((mem_addJointOrbit_iff a s x _).mpr
    ⟨by simpa using addShift_int_mem_addOrbit (mem_addOrbit_self a s) l t, mem_addOrbit_self a x⟩)

private lemma mem_D_addShift_x_nat {r n : ℕ} {a : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
    (hD : IsJointAddShiftInvariant a D) {s : Fin r → ℂ} {x : Fin n → ℂ}
    (hp : (s, x) ∈ D) (m : Fin n) (t : ℕ) : (s, addShift x m ((t : ℂ) * a)) ∈ D :=
  addJointOrbit_subset hD hp ((mem_addJointOrbit_iff a s x _).mpr
    ⟨mem_addOrbit_self a s, by simpa using addShift_int_mem_addOrbit (mem_addOrbit_self a x) m t⟩)

private lemma gridPt_mem_jointOrbit {r n k : ℕ} (a : ℂ) (s0 : Fin r → ℂ) {x0 x1 : Fin n → ℂ}
    (hx1 : x1 ∈ addOrbit a x0) (j : Fin r → Fin k) :
    (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a, x1) ∈ addJointOrbit a s0 x0 :=
  (mem_addJointOrbit_iff a s0 x0 _).mpr
    ⟨(mem_addOrbit_iff a s0 _).mpr ⟨fun i ↦ (j i : ℕ), by ext i; simp⟩, hx1⟩

section CLMBridge
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ}

/-- Canonical group homomorphism from invertible bounded linear operators into `GL(V)`. -/
def clmUnitToGL : (V →L[ℂ] V)ˣ →* LinearMap.GeneralLinearGroup ℂ V :=
  Units.map ContinuousLinearMap.toLinearMapRingHom.toMonoidHom
@[simp] theorem clmUnitToGL_coe (u : (V →L[ℂ] V)ˣ) :
    ((clmUnitToGL u : LinearMap.GeneralLinearGroup ℂ V) : V →ₗ[ℂ] V) =
      (u : V →L[ℂ] V).toLinearMap := by rfl
theorem clmUnitToGL_apply (u : (V →L[ℂ] V)ˣ) (v : V) :
    ((clmUnitToGL u : LinearMap.GeneralLinearGroup ℂ V) : V →ₗ[ℂ] V) v = (u : V →L[ℂ] V) v := by rfl
/-- The homomorphism `clmUnitToGL` is injective. -/
theorem clmUnitToGL_injective : Function.Injective (@clmUnitToGL V _ _) := fun _ _ huv ↦ by
  ext x; exact congrArg (fun g : LinearMap.GeneralLinearGroup ℂ V ↦ (g : V →ₗ[ℂ] V) x) huv

/-- Ordered `k`-step monodromy operator for bounded invertible transition operators. -/
def clmAddMonodromy (a : ℂ) :
    ℕ → (Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ) → Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ
  | 0, _, _, _ => 1
  | k + 1, L, m, x => L m (addShift x m ((k : ℂ) * a)) * clmAddMonodromy a k L m x
@[simp] theorem clmAddMonodromy_zero (a : ℂ) (L : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ)
    (m : Fin n) (x : Fin n → ℂ) : clmAddMonodromy a 0 L m x = 1 := by rfl
@[simp] theorem clmAddMonodromy_succ (a : ℂ) (k : ℕ) (L : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ)
    (m : Fin n) (x : Fin n → ℂ) :
    clmAddMonodromy a (k + 1) L m x =
      L m (addShift x m ((k : ℂ) * a)) * clmAddMonodromy a k L m x := by rfl
/-- Compatibility of `clmAddMonodromy` with `addMonodromy` under `clmUnitToGL`. -/
theorem clmUnitToGL_clmAddMonodromy (a : ℂ) (k : ℕ) (L : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ)
    (m : Fin n) (x : Fin n → ℂ) :
    clmUnitToGL (clmAddMonodromy a k L m x) =
      addMonodromy a k (fun l y ↦ clmUnitToGL (L l y)) m x := by
  induction k with
  | zero => simp
  | succ k ih => simp [map_mul, ih]
/-- Monodromy operators of a `k`-resonant `b`-periodic bounded flat connection commute on `D`. -/
theorem clmAddMonodromy_comm_on {a b : ℂ} {D : Set (Fin n → ℂ)}
    {L : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ} (hD : IsAddShiftInvariant a D)
    (hL : IsAddFlatConnOn a b D (fun i y ↦ clmUnitToGL (L i y)))
    {k : ℕ} (hb : b = (k : ℂ) * a) (l m : Fin n) {x : Fin n → ℂ} (hx : x ∈ D) :
    clmAddMonodromy a k L l x * clmAddMonodromy a k L m x =
      clmAddMonodromy a k L m x * clmAddMonodromy a k L l x := by
  apply clmUnitToGL_injective; simp only [map_mul, clmUnitToGL_clmAddMonodromy]
  exact addMonodromy_comm_on hD hL hb l m hx
/-- Global commutativity of bounded monodromy operators. -/
theorem clmAddMonodromy_comm {a b : ℂ} {L : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ}
    (hL : IsAddFlatConn a b (fun i y ↦ clmUnitToGL (L i y)))
    {k : ℕ} (hb : b = (k : ℂ) * a) (l m : Fin n) (x : Fin n → ℂ) :
    clmAddMonodromy a k L l x * clmAddMonodromy a k L m x =
      clmAddMonodromy a k L m x * clmAddMonodromy a k L l x :=
  clmAddMonodromy_comm_on (isAddShiftInvariant_univ a) (by rwa [isAddFlatConn_def] at hL) hb l m
    (Set.mem_univ x)
end CLMBridge

section CyclotomicHamiltonians
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {r n : ℕ}

/-- First-order cyclotomic Hamiltonian `\tilde X_m(x)` associated with `(L_0, X)`. -/
def cyclotomicHamiltonian (a : ℂ) (k : ℕ) (L₀ : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ)
    (X : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)) (m : Fin n) (x : Fin n → ℂ) : V →L[ℂ] V :=
  ∑ j : Fin k, (↑(clmAddMonodromy a j.1 L₀ m x)⁻¹ : V →L[ℂ] V) *
    X m (addShift x m ((j.1 : ℂ) * a)) * (clmAddMonodromy a j.1 L₀ m x : V →L[ℂ] V)
theorem cyclotomicHamiltonian_apply (a : ℂ) (k : ℕ) (L₀ : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ)
    (X : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)) (m : Fin n) (x : Fin n → ℂ) :
    cyclotomicHamiltonian a k L₀ X m x =
      ∑ j : Fin k, (↑(clmAddMonodromy a j.1 L₀ m x)⁻¹ : V →L[ℂ] V) *
        X m (addShift x m ((j.1 : ℂ) * a)) * (clmAddMonodromy a j.1 L₀ m x : V →L[ℂ] V) := by rfl
/-- First-order scalar monodromy `\tilde \xi_l(s; x)` in the `s_l`-direction. -/
def rankOneLogMonodromyS (a : ℂ) (k : ℕ) (ξ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (l : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ) : ℂ :=
  ∑ j : Fin k, ξ l (addShift s l ((j.1 : ℂ) * a)) x
theorem rankOneLogMonodromyS_apply (a : ℂ) (k : ℕ) (ξ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (l : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    rankOneLogMonodromyS a k ξ l s x = ∑ j : Fin k, ξ l (addShift s l ((j.1 : ℂ) * a)) x := by rfl
/-- First-order scalar monodromy `\tilde \zeta_m(s; x)` in the `x_m`-direction. -/
def rankOneLogMonodromyX (a : ℂ) (k : ℕ) (ζ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) : ℂ :=
  ∑ j : Fin k, ζ m s (addShift x m ((j.1 : ℂ) * a))
theorem rankOneLogMonodromyX_apply (a : ℂ) (k : ℕ) (ζ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    rankOneLogMonodromyX a k ζ m s x = ∑ j : Fin k, ζ m s (addShift x m ((j.1 : ℂ) * a)) := by rfl
/-- Cyclotomic Bethe ansatz equations `\tilde \xi_l(s^0; x^0) = 0` for all `l : Fin r`. -/
def SatisfiesCyclotomicBAE (a : ℂ) (k : ℕ) (ξ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) : Prop :=
  ∀ l : Fin r, rankOneLogMonodromyS a k ξ l s0 x0 = 0
@[simp] theorem satisfiesCyclotomicBAE_iff (a : ℂ) (k : ℕ)
    (ξ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) :
    SatisfiesCyclotomicBAE a k ξ s0 x0 ↔
      ∀ l : Fin r, rankOneLogMonodromyS a k ξ l s0 x0 = 0 := Iff.rfl

private lemma nhdsWithin_zero_neBot : (𝓝[≠] (0 : ℂ)).NeBot := by
  rw [nhdsWithin_neBot]; intro s hs; rcases Metric.mem_nhds_iff.mp hs with ⟨δ, hδ, hball⟩
  refine ⟨((δ / 2 : ℝ) : ℂ), hball ?_, by simp [ne_of_gt hδ]⟩
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith
private lemma tendsto_of_tendsto_inv_smul_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {f₀ f₁ : E} (hf : Tendsto (fun ε : ℂ ↦ ε⁻¹ • (f ε - f₀)) (𝓝[≠] 0) (𝓝 f₁)) :
    Tendsto f (𝓝[≠] 0) (𝓝 f₀) := by
  have h1 : Tendsto (fun ε : ℂ ↦ f₀ + ε • (ε⁻¹ • (f ε - f₀))) (𝓝[≠] 0) (𝓝 f₀) := by
    simpa using (tendsto_const_nhds (x := f₀)).add
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul hf)
  refine h1.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [smul_smul, mul_inv_cancel₀ hε, one_smul, add_sub_cancel]
private lemma tendsto_of_tendsto_inv_mul_sub {f : ℂ → ℂ} {f₀ f₁ : ℂ}
    (hf : Tendsto (fun ε : ℂ ↦ ε⁻¹ * (f ε - f₀)) (𝓝[≠] 0) (𝓝 f₁)) : Tendsto f (𝓝[≠] 0) (𝓝 f₀) :=
  tendsto_of_tendsto_inv_smul_sub (by simpa [smul_eq_mul] using hf)
private lemma tendsto_inv_smul_sub_mul {f g : ℂ → V →L[ℂ] V} {f₀ f₁ g₀ g₁ : V →L[ℂ] V}
    (hf : Tendsto (fun ε : ℂ ↦ ε⁻¹ • (f ε - f₀)) (𝓝[≠] 0) (𝓝 f₁))
    (hg : Tendsto (fun ε : ℂ ↦ ε⁻¹ • (g ε - g₀)) (𝓝[≠] 0) (𝓝 g₁)) :
    Tendsto (fun ε : ℂ ↦ ε⁻¹ • (f ε * g ε - f₀ * g₀)) (𝓝[≠] 0) (𝓝 (f₁ * g₀ + f₀ * g₁)) :=
  ((hf.mul (tendsto_of_tendsto_inv_smul_sub hg)).add
    ((tendsto_const_nhds (x := f₀)).mul hg)).congr fun ε ↦ by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, sub_add_sub_cancel]
private lemma tendsto_inv_mul_sub_mul {f g : ℂ → ℂ} {f₀ f₁ g₀ g₁ : ℂ}
    (hf : Tendsto (fun ε : ℂ ↦ ε⁻¹ * (f ε - f₀)) (𝓝[≠] 0) (𝓝 f₁))
    (hg : Tendsto (fun ε : ℂ ↦ ε⁻¹ * (g ε - g₀)) (𝓝[≠] 0) (𝓝 g₁)) :
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (f ε * g ε - f₀ * g₀)) (𝓝[≠] 0) (𝓝 (f₁ * g₀ + f₀ * g₁)) :=
  ((hf.mul (tendsto_of_tendsto_inv_mul_sub hg)).add
    ((tendsto_const_nhds (x := f₀)).mul hg)).congr fun _ ↦ by ring
private lemma tendsto_inv_mul_sub_prod_range {f : ℕ → ℂ → ℂ} {f₀ g : ℕ → ℂ} (k : ℕ)
    (hf : ∀ j : Fin k, Tendsto (fun ε : ℂ ↦ ε⁻¹ * (f j.1 ε - f₀ j.1))
      (𝓝[≠] 0) (𝓝 (f₀ j.1 * g j.1))) :
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (∏ j ∈ Finset.range k, f j ε - ∏ j ∈ Finset.range k, f₀ j))
      (𝓝[≠] 0) (𝓝 ((∏ j ∈ Finset.range k, f₀ j) * ∑ j : Fin k, g j.1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.prod_range_succ]
    convert tendsto_inv_mul_sub_mul (ih fun j ↦ hf ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩)
      (hf ⟨k, Nat.lt_succ_self k⟩) using 2
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; ring
private lemma tendsto_clm_apply {T : ℂ → V →L[ℂ] V} {v : ℂ → V} {T₀ : V →L[ℂ] V} {v₀ : V}
    (hT : Tendsto T (𝓝[≠] 0) (𝓝 T₀)) (hv : Tendsto v (𝓝[≠] 0) (𝓝 v₀)) :
    Tendsto (fun ε ↦ T ε (v ε)) (𝓝[≠] 0) (𝓝 (T₀ v₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).continuous.tendsto (T₀, v₀)).comp
    (hT.prodMk_nhds hv)
private lemma comm_of_tendsto_inv_smul_sub_one {f g : ℂ → V →L[ℂ] V} {A B : V →L[ℂ] V}
    (hcomm : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), f ε * g ε = g ε * f ε)
    (hf : Tendsto (fun ε : ℂ ↦ ε⁻¹ • (f ε - 1)) (𝓝[≠] 0) (𝓝 A))
    (hg : Tendsto (fun ε : ℂ ↦ ε⁻¹ • (g ε - 1)) (𝓝[≠] 0) (𝓝 B)) : A * B = B * A := by
  have := nhdsWithin_zero_neBot
  refine tendsto_nhds_unique ((hf.mul hg).congr' ?_) (hg.mul hf)
  filter_upwards [hcomm] with ε hε
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]; congr 2
  simp only [sub_mul, mul_sub, one_mul, mul_one, hε]; abel
private lemma eq_of_ev_eq_one_asymp {f g : ℂ → ℂ} {A B : ℂ}
    (heq : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), f ε = g ε)
    (hf : Tendsto (fun ε : ℂ ↦ ε⁻¹ * (f ε - 1)) (𝓝[≠] 0) (𝓝 A))
    (hg : Tendsto (fun ε : ℂ ↦ ε⁻¹ * (g ε - 1)) (𝓝[≠] 0) (𝓝 B)) : A = B := by
  have := nhdsWithin_zero_neBot
  exact tendsto_nhds_unique (hf.congr' (heq.mono fun _ h ↦ by rw [h])) hg

section MonodromyAsymptotics
variable {a b : ℂ} {L : ℂ → Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ}
  {L₀ : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ} {X : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)}
  {φ : ℂ → Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
  {φ₀ ξ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
  {ψ : ℂ → Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
  {ψ₀ ζ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}

/-- Zeroth-order convergence of `clmAddMonodromy`. -/
theorem tendsto_clmAddMonodromy_zero_order (k : ℕ) (m : Fin n) (x : Fin n → ℂ)
    (hL : ∀ j : Fin k, Tendsto (fun ε ↦ (L ε m (addShift x m ((j.1 : ℂ) * a)) : V →L[ℂ] V))
      (𝓝[≠] 0) (𝓝 (L₀ m (addShift x m ((j.1 : ℂ) * a)) : V →L[ℂ] V))) :
    Tendsto (fun ε ↦ (clmAddMonodromy a k (L ε) m x : V →L[ℂ] V))
      (𝓝[≠] 0) (𝓝 (clmAddMonodromy a k L₀ m x : V →L[ℂ] V)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [clmAddMonodromy_succ, Units.val_mul]
    exact (hL ⟨k, Nat.lt_succ_self k⟩).mul (ih fun j ↦ hL ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩)
section CLMAsymp
variable (k : ℕ) (m : Fin n) (x : Fin n → ℂ)
  (hL : ∀ j : Fin k, Tendsto (fun ε : ℂ ↦ ε⁻¹ •
      ((L ε m (addShift x m ((j.1 : ℂ) * a)) : V →L[ℂ] V) -
        (L₀ m (addShift x m ((j.1 : ℂ) * a)) : V →L[ℂ] V)))
    (𝓝[≠] 0) (𝓝 ((L₀ m (addShift x m ((j.1 : ℂ) * a)) : V →L[ℂ] V) *
      X m (addShift x m ((j.1 : ℂ) * a)))))
include hL
/-- First-order asymptotics of `clmAddMonodromy` around `clmAddMonodromy a k L₀ m x`. -/
theorem tendsto_clmAddMonodromy :
    Tendsto (fun ε : ℂ ↦ ε⁻¹ • ((clmAddMonodromy a k (L ε) m x : V →L[ℂ] V) -
        (clmAddMonodromy a k L₀ m x : V →L[ℂ] V)))
      (𝓝[≠] 0) (𝓝 ((clmAddMonodromy a k L₀ m x : V →L[ℂ] V) *
        cyclotomicHamiltonian a k L₀ X m x)) := by
  induction k with
  | zero => simp [cyclotomicHamiltonian]
  | succ k ih =>
    simp only [clmAddMonodromy_succ, Units.val_mul]
    convert tendsto_inv_smul_sub_mul (hL ⟨k, Nat.lt_succ_self k⟩)
      (ih fun j ↦ hL ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) using 2
    rw [cyclotomicHamiltonian_apply, Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, ← cyclotomicHamiltonian_apply]
    rw [add_comm]; simp only [mul_assoc]
    rw [← mul_assoc (clmAddMonodromy a k L₀ m x : V →L[ℂ] V), Units.mul_inv, one_mul]
/-- First-order monodromy asymptotics when the `ε = 0` monodromy is the identity. -/
theorem tendsto_clmAddMonodromy_eq_one (hL₀ : clmAddMonodromy a k L₀ m x = 1) :
    Tendsto (fun ε : ℂ ↦ ε⁻¹ • ((clmAddMonodromy a k (L ε) m x : V →L[ℂ] V) - 1))
      (𝓝[≠] 0) (𝓝 (cyclotomicHamiltonian a k L₀ X m x)) := by
  simpa [hL₀] using tendsto_clmAddMonodromy (a := a) k m x hL
end CLMAsymp

/-- Zeroth-order convergence of `rankOneMonodromyS`. -/
theorem tendsto_rankOneMonodromyS_zero_order (k : ℕ) (l : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ)
    (hφ : ∀ j : Fin k, Tendsto (fun ε ↦ φ ε l (addShift s l ((j.1 : ℂ) * a)) x)
      (𝓝[≠] 0) (𝓝 (φ₀ l (addShift s l ((j.1 : ℂ) * a)) x))) :
    Tendsto (fun ε ↦ rankOneMonodromyS a k (φ ε) l s x)
      (𝓝[≠] 0) (𝓝 (rankOneMonodromyS a k φ₀ l s x)) := by
  simp_rw [rankOneMonodromyS_apply]
  exact tendsto_finsetProd _ fun j hj ↦ hφ ⟨j, Finset.mem_range.mp hj⟩
section SAsymp
variable (k : ℕ) (l : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ)
  (hφ : ∀ j : Fin k, Tendsto (fun ε : ℂ ↦ ε⁻¹ * (φ ε l (addShift s l ((j.1 : ℂ) * a)) x -
      φ₀ l (addShift s l ((j.1 : ℂ) * a)) x))
    (𝓝[≠] 0) (𝓝 (φ₀ l (addShift s l ((j.1 : ℂ) * a)) x * ξ l (addShift s l ((j.1 : ℂ) * a)) x)))
include hφ
/-- First-order asymptotics of `rankOneMonodromyS`. -/
theorem tendsto_rankOneMonodromyS :
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (rankOneMonodromyS a k (φ ε) l s x -
        rankOneMonodromyS a k φ₀ l s x))
      (𝓝[≠] 0) (𝓝 (rankOneMonodromyS a k φ₀ l s x * rankOneLogMonodromyS a k ξ l s x)) := by
  simp_rw [rankOneMonodromyS_apply, rankOneLogMonodromyS_apply]
  exact tendsto_inv_mul_sub_prod_range
    (f := fun j ε ↦ φ ε l (addShift s l ((j : ℂ) * a)) x)
    (f₀ := fun j ↦ φ₀ l (addShift s l ((j : ℂ) * a)) x)
    (g := fun j ↦ ξ l (addShift s l ((j : ℂ) * a)) x) k hφ
/-- First-order asymptotics of `rankOneMonodromyS` when the `ε = 0` monodromy equals `1`. -/
theorem tendsto_rankOneMonodromyS_eq_one (hφ₀ : rankOneMonodromyS a k φ₀ l s x = 1) :
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (rankOneMonodromyS a k (φ ε) l s x - 1))
      (𝓝[≠] 0) (𝓝 (rankOneLogMonodromyS a k ξ l s x)) := by
  simpa [hφ₀] using tendsto_rankOneMonodromyS (a := a) k l s x hφ
end SAsymp

/-- Zeroth-order convergence of `rankOneMonodromyX`. -/
theorem tendsto_rankOneMonodromyX_zero_order (k : ℕ) (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ)
    (hψ : ∀ j : Fin k, Tendsto (fun ε ↦ ψ ε m s (addShift x m ((j.1 : ℂ) * a)))
      (𝓝[≠] 0) (𝓝 (ψ₀ m s (addShift x m ((j.1 : ℂ) * a))))) :
    Tendsto (fun ε ↦ rankOneMonodromyX a k (ψ ε) m s x)
      (𝓝[≠] 0) (𝓝 (rankOneMonodromyX a k ψ₀ m s x)) := by
  simp_rw [rankOneMonodromyX_apply]
  exact tendsto_finsetProd _ fun j hj ↦ hψ ⟨j, Finset.mem_range.mp hj⟩
section XAsymp
variable (k : ℕ) (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ)
  (hψ : ∀ j : Fin k, Tendsto (fun ε : ℂ ↦ ε⁻¹ * (ψ ε m s (addShift x m ((j.1 : ℂ) * a)) -
      ψ₀ m s (addShift x m ((j.1 : ℂ) * a))))
    (𝓝[≠] 0) (𝓝 (ψ₀ m s (addShift x m ((j.1 : ℂ) * a)) * ζ m s (addShift x m ((j.1 : ℂ) * a)))))
include hψ
/-- First-order asymptotics of `rankOneMonodromyX`. -/
theorem tendsto_rankOneMonodromyX :
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (rankOneMonodromyX a k (ψ ε) m s x -
        rankOneMonodromyX a k ψ₀ m s x))
      (𝓝[≠] 0) (𝓝 (rankOneMonodromyX a k ψ₀ m s x * rankOneLogMonodromyX a k ζ m s x)) := by
  simp_rw [rankOneMonodromyX_apply, rankOneLogMonodromyX_apply]
  exact tendsto_inv_mul_sub_prod_range
    (f := fun j ε ↦ ψ ε m s (addShift x m ((j : ℂ) * a)))
    (f₀ := fun j ↦ ψ₀ m s (addShift x m ((j : ℂ) * a)))
    (g := fun j ↦ ζ m s (addShift x m ((j : ℂ) * a))) k hψ
/-- First-order asymptotics of `rankOneMonodromyX` when the `ε = 0` monodromy equals `1`. -/
theorem tendsto_rankOneMonodromyX_eq_one (hψ₀ : rankOneMonodromyX a k ψ₀ m s x = 1) :
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (rankOneMonodromyX a k (ψ ε) m s x - 1))
      (𝓝[≠] 0) (𝓝 (rankOneLogMonodromyX a k ζ m s x)) := by
  simpa [hψ₀] using tendsto_rankOneMonodromyX (a := a) k m s x hψ
end XAsymp

/-- Pairwise commutativity of cyclotomic Hamiltonians on a shift-invariant domain `D`. -/
theorem cyclotomicHamiltonian_comm_on {D : Set (Fin n → ℂ)} (hD : IsAddShiftInvariant a D)
    (hL_flat : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), IsAddFlatConnOn a b D (fun i y ↦ clmUnitToGL (L ε i y)))
    {k : ℕ} (hb : b = (k : ℂ) * a) {x : Fin n → ℂ} (hx : x ∈ D) (l m : Fin n)
    (hL_lim : ∀ y ∈ D, ∀ i : Fin n,
      Tendsto (fun ε : ℂ ↦ ε⁻¹ • ((L ε i y : V →L[ℂ] V) - (L₀ i y : V →L[ℂ] V)))
        (𝓝[≠] 0) (𝓝 ((L₀ i y : V →L[ℂ] V) * X i y)))
    (hL₀_l : clmAddMonodromy a k L₀ l x = 1) (hL₀_m : clmAddMonodromy a k L₀ m x = 1) :
    cyclotomicHamiltonian a k L₀ X l x * cyclotomicHamiltonian a k L₀ X m x =
      cyclotomicHamiltonian a k L₀ X m x * cyclotomicHamiltonian a k L₀ X l x := by
  refine comm_of_tendsto_inv_smul_sub_one ?_
    (tendsto_clmAddMonodromy_eq_one k l x (fun j ↦ hL_lim _ (hD.addShift_nat hx l j.1) l) hL₀_l)
    (tendsto_clmAddMonodromy_eq_one k m x (fun j ↦ hL_lim _ (hD.addShift_nat hx m j.1) m) hL₀_m)
  filter_upwards [hL_flat] with ε hε
  exact congrArg Units.val (clmAddMonodromy_comm_on hD hε hb l m hx)
/-- Global pairwise commutativity of cyclotomic Hamiltonians. -/
theorem cyclotomicHamiltonian_comm
    (hL_flat : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), IsAddFlatConn a b (fun i y ↦ clmUnitToGL (L ε i y)))
    {k : ℕ} (hb : b = (k : ℂ) * a) (x : Fin n → ℂ) (l m : Fin n)
    (hL_lim : ∀ y : Fin n → ℂ, ∀ i : Fin n,
      Tendsto (fun ε : ℂ ↦ ε⁻¹ • ((L ε i y : V →L[ℂ] V) - (L₀ i y : V →L[ℂ] V)))
        (𝓝[≠] 0) (𝓝 ((L₀ i y : V →L[ℂ] V) * X i y)))
    (hL₀_l : clmAddMonodromy a k L₀ l x = 1) (hL₀_m : clmAddMonodromy a k L₀ m x = 1) :
    cyclotomicHamiltonian a k L₀ X l x * cyclotomicHamiltonian a k L₀ X m x =
      cyclotomicHamiltonian a k L₀ X m x * cyclotomicHamiltonian a k L₀ X l x :=
  cyclotomicHamiltonian_comm_on (isAddShiftInvariant_univ a)
    (by simpa [isAddFlatConn_def] using hL_flat) hb (Set.mem_univ x) l m
    (fun y _ i ↦ hL_lim y i) hL₀_l hL₀_m
end MonodromyAsymptotics

section LogMonodromyInvariance
variable {a b : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
  {φ : ℂ → Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
  {ψ : ℂ → Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
  {φ₀ ξ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
  {ψ₀ ζ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}

section On
variable (hD : IsJointAddShiftInvariant a D)
  (hconn : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), IsRankOneAddFlatConnOn a b D (φ ε) (ψ ε))
  {k : ℕ} (hb : b = (k : ℂ) * a)
include hD hconn hb

section S
variable (hφ : ∀ s x, (s, x) ∈ D → ∀ l' : Fin r,
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (φ ε l' s x - φ₀ l' s x)) (𝓝[≠] 0) (𝓝 (φ₀ l' s x * ξ l' s x)))
  (hφ₀ : ∀ s x, (s, x) ∈ D → ∀ l' : Fin r, rankOneMonodromyS a k φ₀ l' s x = 1)
include hφ hφ₀

/-- `a`-periodicity of `\tilde \xi_l(s; x)` in `s` on `D`. -/
theorem rankOneLogMonodromyS_shift_s_on (l i : Fin r) {s : Fin r → ℂ} {x : Fin n → ℂ}
    (hp : (s, x) ∈ D) :
    rankOneLogMonodromyS a k ξ l (addShift s i a) x = rankOneLogMonodromyS a k ξ l s x :=
  have hp' : (addShift s i a, x) ∈ D := by simpa using mem_D_addShift_s_nat hD hp i 1
  eq_of_ev_eq_one_asymp (hconn.mono fun _ hε ↦ rankOneMonodromyS_shift_s_on hD hε hb l i hp)
    (tendsto_rankOneMonodromyS_eq_one (a := a) k l _ x
      (fun j ↦ hφ _ x (mem_D_addShift_s_nat hD hp' l j.1) l) (hφ₀ _ x hp' l))
    (tendsto_rankOneMonodromyS_eq_one (a := a) k l s x
      (fun j ↦ hφ _ x (mem_D_addShift_s_nat hD hp l j.1) l) (hφ₀ s x hp l))
/-- `a`-periodicity of `\tilde \xi_l(s; x)` in `x` on `D`. -/
theorem rankOneLogMonodromyS_shift_x_on (l : Fin r) (m : Fin n) {s : Fin r → ℂ} {x : Fin n → ℂ}
    (hp : (s, x) ∈ D) :
    rankOneLogMonodromyS a k ξ l s (addShift x m a) = rankOneLogMonodromyS a k ξ l s x :=
  have hp' : (s, addShift x m a) ∈ D := by simpa using mem_D_addShift_x_nat hD hp m 1
  eq_of_ev_eq_one_asymp (hconn.mono fun _ hε ↦ rankOneMonodromyS_shift_x_on hD hε hb l m hp)
    (tendsto_rankOneMonodromyS_eq_one (a := a) k l s _
      (fun j ↦ hφ _ _ (mem_D_addShift_s_nat hD hp' l j.1) l) (hφ₀ s _ hp' l))
    (tendsto_rankOneMonodromyS_eq_one (a := a) k l s x
      (fun j ↦ hφ _ x (mem_D_addShift_s_nat hD hp l j.1) l) (hφ₀ s x hp l))
/-- `\tilde \xi_l(s; x)` is constant on every joint orbit inside `D`. -/
theorem rankOneLogMonodromyS_eq_on_orbit (l : Fin r) {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ D) (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) :
    rankOneLogMonodromyS a k ξ l s1 x1 = rankOneLogMonodromyS a k ξ l s0 x0 :=
  eq_on_jointOrbit_of_shift hD
    (fun _ _ hp i ↦ rankOneLogMonodromyS_shift_s_on hD hconn hb hφ hφ₀ l i hp)
    (fun _ _ hp m ↦ rankOneLogMonodromyS_shift_x_on hD hconn hb hφ hφ₀ l m hp) hp0 hp1
/-- Solutions to the cyclotomic Bethe ansatz equations are closed under orbits inside `D`. -/
theorem satisfiesCyclotomicBAE_of_mem_orbit {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ D) (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0)
    (hbae : SatisfiesCyclotomicBAE a k ξ s0 x0) : SatisfiesCyclotomicBAE a k ξ s1 x1 := fun l ↦ by
  rw [rankOneLogMonodromyS_eq_on_orbit hD hconn hb hφ hφ₀ l hp0 hp1,
    (satisfiesCyclotomicBAE_iff a k ξ s0 x0).mp hbae l]
end S

section X
variable (hψ : ∀ s x, (s, x) ∈ D → ∀ m' : Fin n,
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (ψ ε m' s x - ψ₀ m' s x)) (𝓝[≠] 0) (𝓝 (ψ₀ m' s x * ζ m' s x)))
  (hψ₀ : ∀ s x, (s, x) ∈ D → ∀ m' : Fin n, rankOneMonodromyX a k ψ₀ m' s x = 1)
include hψ hψ₀

/-- `a`-periodicity of `\tilde \zeta_m(s; x)` in `s` on `D`. -/
theorem rankOneLogMonodromyX_shift_s_on (m : Fin n) (i : Fin r) {s : Fin r → ℂ} {x : Fin n → ℂ}
    (hp : (s, x) ∈ D) :
    rankOneLogMonodromyX a k ζ m (addShift s i a) x = rankOneLogMonodromyX a k ζ m s x :=
  have hp' : (addShift s i a, x) ∈ D := by simpa using mem_D_addShift_s_nat hD hp i 1
  eq_of_ev_eq_one_asymp (hconn.mono fun _ hε ↦ rankOneMonodromyX_shift_s_on hD hε hb m i hp)
    (tendsto_rankOneMonodromyX_eq_one (a := a) k m _ x
      (fun j ↦ hψ _ _ (mem_D_addShift_x_nat hD hp' m j.1) m) (hψ₀ _ x hp' m))
    (tendsto_rankOneMonodromyX_eq_one (a := a) k m s x
      (fun j ↦ hψ s _ (mem_D_addShift_x_nat hD hp m j.1) m) (hψ₀ s x hp m))
/-- `a`-periodicity of `\tilde \zeta_m(s; x)` in `x` on `D`. -/
theorem rankOneLogMonodromyX_shift_x_on (m j : Fin n) {s : Fin r → ℂ} {x : Fin n → ℂ}
    (hp : (s, x) ∈ D) :
    rankOneLogMonodromyX a k ζ m s (addShift x j a) = rankOneLogMonodromyX a k ζ m s x :=
  have hp' : (s, addShift x j a) ∈ D := by simpa using mem_D_addShift_x_nat hD hp j 1
  eq_of_ev_eq_one_asymp (hconn.mono fun _ hε ↦ rankOneMonodromyX_shift_x_on hD hε hb m j hp)
    (tendsto_rankOneMonodromyX_eq_one (a := a) k m s _
      (fun t ↦ hψ s _ (mem_D_addShift_x_nat hD hp' m t.1) m) (hψ₀ s _ hp' m))
    (tendsto_rankOneMonodromyX_eq_one (a := a) k m s x
      (fun t ↦ hψ s _ (mem_D_addShift_x_nat hD hp m t.1) m) (hψ₀ s x hp m))
/-- `\tilde \zeta_m(s; x)` is constant on every joint orbit inside `D`. -/
theorem rankOneLogMonodromyX_eq_on_orbit (m : Fin n) {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ D) (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) :
    rankOneLogMonodromyX a k ζ m s1 x1 = rankOneLogMonodromyX a k ζ m s0 x0 :=
  eq_on_jointOrbit_of_shift hD
    (fun _ _ hp i ↦ rankOneLogMonodromyX_shift_s_on hD hconn hb hψ hψ₀ m i hp)
    (fun _ _ hp j ↦ rankOneLogMonodromyX_shift_x_on hD hconn hb hψ hψ₀ m j hp) hp0 hp1
end X
end On

section Global
variable (hconn : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), IsRankOneAddFlatConn a b (φ ε) (ψ ε))
  {k : ℕ} (hb : b = (k : ℂ) * a)
include hconn hb

section S
variable (hφ : ∀ s x, ∀ l' : Fin r,
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (φ ε l' s x - φ₀ l' s x)) (𝓝[≠] 0) (𝓝 (φ₀ l' s x * ξ l' s x)))
  (hφ₀ : ∀ s x, ∀ l' : Fin r, rankOneMonodromyS a k φ₀ l' s x = 1)
include hφ hφ₀
/-- Global `a`-periodicity of `\tilde \xi_l(s; x)` in `s`. -/
theorem rankOneLogMonodromyS_shift_s (l i : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    rankOneLogMonodromyS a k ξ l (addShift s i a) x = rankOneLogMonodromyS a k ξ l s x :=
  rankOneLogMonodromyS_shift_s_on (isJointAddShiftInvariant_univ a)
    (by simpa [isRankOneAddFlatConn_def] using hconn) hb
    (fun s x _ l' ↦ hφ s x l') (fun s x _ l' ↦ hφ₀ s x l') l i (Set.mem_univ _)
/-- Global `a`-periodicity of `\tilde \xi_l(s; x)` in `x`. -/
theorem rankOneLogMonodromyS_shift_x (l : Fin r) (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    rankOneLogMonodromyS a k ξ l s (addShift x m a) = rankOneLogMonodromyS a k ξ l s x :=
  rankOneLogMonodromyS_shift_x_on (isJointAddShiftInvariant_univ a)
    (by simpa [isRankOneAddFlatConn_def] using hconn) hb
    (fun s x _ l' ↦ hφ s x l') (fun s x _ l' ↦ hφ₀ s x l') l m (Set.mem_univ _)
end S

section X
variable (hψ : ∀ s x, ∀ m' : Fin n,
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (ψ ε m' s x - ψ₀ m' s x)) (𝓝[≠] 0) (𝓝 (ψ₀ m' s x * ζ m' s x)))
  (hψ₀ : ∀ s x, ∀ m' : Fin n, rankOneMonodromyX a k ψ₀ m' s x = 1)
include hψ hψ₀
/-- Global `a`-periodicity of `\tilde \zeta_m(s; x)` in `s`. -/
theorem rankOneLogMonodromyX_shift_s (m : Fin n) (i : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    rankOneLogMonodromyX a k ζ m (addShift s i a) x = rankOneLogMonodromyX a k ζ m s x :=
  rankOneLogMonodromyX_shift_s_on (isJointAddShiftInvariant_univ a)
    (by simpa [isRankOneAddFlatConn_def] using hconn) hb
    (fun s x _ m' ↦ hψ s x m') (fun s x _ m' ↦ hψ₀ s x m') m i (Set.mem_univ _)
/-- Global `a`-periodicity of `\tilde \zeta_m(s; x)` in `x`. -/
theorem rankOneLogMonodromyX_shift_x (m j : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    rankOneLogMonodromyX a k ζ m s (addShift x j a) = rankOneLogMonodromyX a k ζ m s x :=
  rankOneLogMonodromyX_shift_x_on (isJointAddShiftInvariant_univ a)
    (by simpa [isRankOneAddFlatConn_def] using hconn) hb
    (fun s x _ m' ↦ hψ s x m') (fun s x _ m' ↦ hψ₀ s x m') m j (Set.mem_univ _)
end X
end Global
end LogMonodromyInvariance

section CyclotomicLimitTheorems
variable {a b : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
  {L : ℂ → Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ} {L₀ : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)ˣ}
  {X : Fin n → (Fin n → ℂ) → (V →L[ℂ] V)}
  {φ : ℂ → Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
  {ψ : ℂ → Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
  {φ₀ ξ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
  {ψ₀ ζ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
  {w : ℂ → (Fin r → ℂ) → (Fin n → ℂ) → V} {w₀ : (Fin r → ℂ) → (Fin n → ℂ) → V}
  {g : ℂ → Fin r → Fin n → (Fin r → ℂ) → (Fin n → ℂ) → V}
  {g₀ : Fin r → Fin n → (Fin r → ℂ) → (Fin n → ℂ) → V}

/-- The pointwise limit of rank-`1` flat connections with nonvanishing limit values is flat. -/
theorem isRankOneAddFlatConnOn_of_tendsto (hD : IsJointAddShiftInvariant a D)
    {k : ℕ} (hb : b = (k : ℂ) * a)
    (hconn : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), IsRankOneAddFlatConnOn a b D (φ ε) (ψ ε))
    (hφ : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, Tendsto (fun ε ↦ φ ε l s x) (𝓝[≠] 0) (𝓝 (φ₀ l s x)))
    (hψ : ∀ s x, (s, x) ∈ D → ∀ m : Fin n, Tendsto (fun ε ↦ ψ ε m s x) (𝓝[≠] 0) (𝓝 (ψ₀ m s x)))
    (hφ₀_ne : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, φ₀ l s x ≠ 0)
    (hψ₀_ne : ∀ s x, (s, x) ∈ D → ∀ m : Fin n, ψ₀ m s x ≠ 0) :
    IsRankOneAddFlatConnOn a b D φ₀ ψ₀ := by
  have := nhdsWithin_zero_neBot
  have hlim : ∀ {u v : ℂ → ℂ} {u₀ v₀ : ℂ}, Tendsto u (𝓝[≠] 0) (𝓝 u₀) →
      Tendsto v (𝓝[≠] 0) (𝓝 v₀) → (∀ᶠ ε in 𝓝[≠] (0 : ℂ), u ε = v ε) → u₀ = v₀ :=
    fun hu hv h ↦ tendsto_nhds_unique (hu.congr' h) hv
  refine ⟨hφ₀_ne, hψ₀_ne,
    fun s x hp l i ↦ hlim (hφ _ x (hb ▸ mem_D_addShift_s_nat hD hp i k) l) (hφ s x hp l)
      (hconn.mono fun _ hε ↦ hε.phi_per_s s x hp l i),
    fun s x hp l m ↦ hlim (hφ s _ (hb ▸ mem_D_addShift_x_nat hD hp m k) l) (hφ s x hp l)
      (hconn.mono fun _ hε ↦ hε.phi_per_x s x hp l m),
    fun s x hp m i ↦ hlim (hψ _ x (hb ▸ mem_D_addShift_s_nat hD hp i k) m) (hψ s x hp m)
      (hconn.mono fun _ hε ↦ hε.psi_per_s s x hp m i),
    fun s x hp m j ↦ hlim (hψ s _ (hb ▸ mem_D_addShift_x_nat hD hp j k) m) (hψ s x hp m)
      (hconn.mono fun _ hε ↦ hε.psi_per_x s x hp m j),
    fun s x hp l i ↦ hlim ((hφ _ x (((isJointAddShiftInvariant_iff a D).mp hD _ hp).1 i).1 l).mul
      (hφ s x hp i)) ((hφ _ x (((isJointAddShiftInvariant_iff a D).mp hD _ hp).1 l).1 i).mul
      (hφ s x hp l)) (hconn.mono fun _ hε ↦ hε.phi_phi s x hp l i),
    fun s x hp m j ↦ hlim ((hψ s _ (((isJointAddShiftInvariant_iff a D).mp hD _ hp).2 j).1 m).mul
      (hψ s x hp j)) ((hψ s _ (((isJointAddShiftInvariant_iff a D).mp hD _ hp).2 m).1 j).mul
      (hψ s x hp m)) (hconn.mono fun _ hε ↦ hε.psi_psi s x hp m j),
    fun s x hp i m ↦ hlim ((hψ _ x (((isJointAddShiftInvariant_iff a D).mp hD _ hp).1 i).1 m).mul
      (hφ s x hp i)) ((hφ s _ (((isJointAddShiftInvariant_iff a D).mp hD _ hp).2 m).1 i).mul
      (hψ s x hp m)) (hconn.mono fun _ hε ↦ hε.psi_phi s x hp i m)⟩

section TendstoOn
variable (hD : IsJointAddShiftInvariant a D)
  (hconn : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), IsRankOneAddFlatConnOn a b D (φ ε) (ψ ε))
  (hconn₀ : IsRankOneAddFlatConnOn a b D φ₀ ψ₀) (ha : a ≠ 0)
  (hφ : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, Tendsto (fun ε ↦ φ ε l s x) (𝓝[≠] 0) (𝓝 (φ₀ l s x)))
  (hψ : ∀ s x, (s, x) ∈ D → ∀ m : Fin n, Tendsto (fun ε ↦ ψ ε m s x) (𝓝[≠] 0) (𝓝 (ψ₀ m s x)))
include hD hconn hconn₀ ha hφ hψ

/-- Convergence of parallel transport along a joint orbit inside `D`. -/
theorem tendsto_parallelTransport_on {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ D) (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) :
    Tendsto (fun ε ↦ parallelTransport a (φ ε) (ψ ε) (s0, x0) (s1, x1))
      (𝓝[≠] 0) (𝓝 (parallelTransport a φ₀ ψ₀ (s0, x0) (s1, x1))) := by
  have hback : ∀ {c u v : ℂ → ℂ} {c₀ u₀ v₀ : ℂ}, Tendsto c (𝓝[≠] 0) (𝓝 c₀) → c₀ ≠ 0 →
      Tendsto u (𝓝[≠] 0) (𝓝 u₀) → (∀ᶠ ε in 𝓝[≠] (0 : ℂ), c ε ≠ 0 ∧ u ε = c ε * v ε) →
      u₀ = c₀ * v₀ → Tendsto v (𝓝[≠] 0) (𝓝 v₀) := fun {c u v c₀ u₀ v₀} hc hc₀ hu hev heq₀ ↦ by
    rw [show v₀ = c₀⁻¹ * u₀ by rw [heq₀, inv_mul_cancel_left₀ hc₀]]
    refine ((hc.inv₀ hc₀).mul hu).congr' ?_
    filter_upwards [hev] with ε ⟨hce, hve⟩; rw [hve, inv_mul_cancel_left₀ hce]
  let S : Set ((Fin r → ℂ) × (Fin n → ℂ)) :=
    { p | p ∈ addJointOrbit a s0 x0 ∧ Tendsto (fun ε ↦ parallelTransport a (φ ε) (ψ ε) (s0, x0) p)
        (𝓝[≠] 0) (𝓝 (parallelTransport a φ₀ ψ₀ (s0, x0) p)) }
  have hS : IsJointAddShiftInvariant a S := by
    rw [isJointAddShiftInvariant_iff]; rintro ⟨s, x⟩ ⟨horb, ht⟩
    have hD' := (isJointAddShiftInvariant_iff a D).mp hD (s, x) (addJointOrbit_subset hD hp0 horb)
    have hO := (isJointAddShiftInvariant_iff a _).mp
      (isJointAddShiftInvariant_addJointOrbit a s0 x0) (s, x) horb
    refine ⟨fun l ↦ ⟨⟨(hO.1 l).1, ?_⟩, ⟨(hO.1 l).2, ?_⟩⟩,
      fun m ↦ ⟨⟨(hO.2 m).1, ?_⟩, ⟨(hO.2 m).2, ?_⟩⟩⟩
    · rw [parallelTransport_step_s_on hD hconn₀ ha hp0 horb l]
      exact ((hφ s x (addJointOrbit_subset hD hp0 horb) l).mul ht).congr'
        (hconn.mono fun _ hε ↦ (parallelTransport_step_s_on hD hε ha hp0 horb l).symm)
    · exact hback (hφ _ x (hD'.1 l).2 l) (hconn₀.phi_ne_zero _ x (hD'.1 l).2 l) ht
        (hconn.mono fun _ hε ↦ ⟨hε.phi_ne_zero _ x (hD'.1 l).2 l,
          by simpa using parallelTransport_step_s_on hD hε ha hp0 (hO.1 l).2 l⟩)
        (by simpa using parallelTransport_step_s_on hD hconn₀ ha hp0 (hO.1 l).2 l)
    · rw [parallelTransport_step_x_on hD hconn₀ ha hp0 horb m]
      exact ((hψ s x (addJointOrbit_subset hD hp0 horb) m).mul ht).congr'
        (hconn.mono fun _ hε ↦ (parallelTransport_step_x_on hD hε ha hp0 horb m).symm)
    · exact hback (hψ s _ (hD'.2 m).2 m) (hconn₀.psi_ne_zero s _ (hD'.2 m).2 m) ht
        (hconn.mono fun _ hε ↦ ⟨hε.psi_ne_zero s _ (hD'.2 m).2 m,
          by simpa using parallelTransport_step_x_on hD hε ha hp0 (hO.2 m).2 m⟩)
        (by simpa using parallelTransport_step_x_on hD hconn₀ ha hp0 (hO.2 m).2 m)
  exact (addJointOrbit_subset hS
    ⟨mem_addJointOrbit_self a s0 x0, by simp [parallelTransport_self ha]⟩ hp1).2

/-- Convergence of the discrete integral along a joint orbit inside `D`. -/
theorem tendsto_discreteIntegral_on {f : ℂ → (Fin r → ℂ) → (Fin n → ℂ) → V}
    {f₀ : (Fin r → ℂ) → (Fin n → ℂ) → V}
    (hf : ∀ s x, (s, x) ∈ D → Tendsto (fun ε ↦ f ε s x) (𝓝[≠] 0) (𝓝 (f₀ s x)))
    (k : ℕ) {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D)
    (hx1 : x1 ∈ addOrbit a x0) :
    Tendsto (fun ε ↦ discreteIntegral a k (φ ε) (ψ ε) s0 x0 (f ε) x1)
      (𝓝[≠] 0) (𝓝 (discreteIntegral a k φ₀ ψ₀ s0 x0 f₀ x1)) := by
  simp_rw [discreteIntegral_apply]
  exact tendsto_finsetSum _ fun j _ ↦ (tendsto_parallelTransport_on hD hconn hconn₀ ha hφ hψ hp0
    (gridPt_mem_jointOrbit a s0 hx1 j)).smul
    (hf _ x1 (addJointOrbit_subset hD hp0 (gridPt_mem_jointOrbit a s0 hx1 j)))
/-- Convergence of the fixed-coordinate discrete integral along a joint orbit inside `D`. -/
theorem tendsto_discreteIntegralFixed_on {f : ℂ → (Fin r → ℂ) → (Fin n → ℂ) → V}
    {f₀ : (Fin r → ℂ) → (Fin n → ℂ) → V}
    (hf : ∀ s x, (s, x) ∈ D → Tendsto (fun ε ↦ f ε s x) (𝓝[≠] 0) (𝓝 (f₀ s x)))
    (k : ℕ) (l : Fin r) {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D)
    (hx1 : x1 ∈ addOrbit a x0) :
    Tendsto (fun ε ↦ discreteIntegralFixed a k (φ ε) (ψ ε) s0 x0 l (f ε) x1)
      (𝓝[≠] 0) (𝓝 (discreteIntegralFixed a k φ₀ ψ₀ s0 x0 l f₀ x1)) := by
  simp_rw [discreteIntegralFixed_apply]
  exact tendsto_finsetSum _ fun j _ ↦ (tendsto_parallelTransport_on hD hconn hconn₀ ha hφ hψ hp0
    (gridPt_mem_jointOrbit a s0 hx1 j)).smul
    (hf _ x1 (addJointOrbit_subset hD hp0 (gridPt_mem_jointOrbit a s0 hx1 j)))
/-- Convergence of the integral section `I(x^1)` to `I^{(0)}(x^1)` on `D`. -/
theorem tendsto_integralSection_on
    (hw : ∀ s x, (s, x) ∈ D → Tendsto (fun ε ↦ w ε s x) (𝓝[≠] 0) (𝓝 (w₀ s x)))
    (k : ℕ) {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D)
    (hx1 : x1 ∈ addOrbit a x0) :
    Tendsto (fun ε ↦ integralSection a k (φ ε) (ψ ε) (w ε) s0 x0 x1)
      (𝓝[≠] 0) (𝓝 (integralSection a k φ₀ ψ₀ w₀ s0 x0 x1)) := by
  simp_rw [integralSection_apply]
  exact tendsto_discreteIntegral_on hD hconn hconn₀ ha hφ hψ hw k hp0 hx1
/-- Convergence of the boundary error term `\tilde g_{l,m}(s^0; x^1)` on `D`. -/
theorem tendsto_tildeG_on {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D)
    (hx1 : x1 ∈ addOrbit a x0)
    (hL : ∀ x ∈ addOrbit a x0, ∀ m' : Fin n,
      Tendsto (fun ε ↦ (L ε m' x : V →L[ℂ] V)) (𝓝[≠] 0) (𝓝 (L₀ m' x : V →L[ℂ] V)))
    (hg : ∀ s x, (s, x) ∈ D → ∀ l' : Fin r, ∀ m' : Fin n,
      Tendsto (fun ε ↦ g ε l' m' s x) (𝓝[≠] 0) (𝓝 (g₀ l' m' s x)))
    (k : ℕ) (l : Fin r) (m : Fin n) :
    Tendsto (fun ε ↦ tildeG a k (fun i y ↦ clmUnitToGL (L ε i y)) (φ ε) (ψ ε) (g ε) s0 x0 l m x1)
      (𝓝[≠] 0) (𝓝 (tildeG a k (fun i y ↦ clmUnitToGL (L₀ i y)) φ₀ ψ₀ g₀ s0 x0 l m x1)) := by
  simp_rw [tildeG_apply, addMonodromyFrom_apply, ← clmUnitToGL_clmAddMonodromy, clmUnitToGL_apply]
  refine tendsto_finsetSum _ fun j _ ↦ tendsto_clm_apply
    (tendsto_clmAddMonodromy_zero_order (a := a) (k - (j.1 + 1)) m
      (addShift x1 m (((j.1 + 1 : ℕ) : ℂ) * a)) fun t ↦ hL _ ?_ m)
    (tendsto_discreteIntegralFixed_on hD hconn hconn₀ ha hφ hψ
      (fun s x hp ↦ hg s x hp l m) k l hp0 (by simpa using addShift_int_mem_addOrbit hx1 m j.1))
  simpa [addShift_addShift_same, Nat.cast_add, add_mul] using
    addShift_int_mem_addOrbit hx1 m ((j.1 + 1 + t.1 : ℕ) : ℤ)
end TendstoOn

section TendstoGlobal
variable (hconn : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), IsRankOneAddFlatConn a b (φ ε) (ψ ε))
  (hconn₀ : IsRankOneAddFlatConn a b φ₀ ψ₀) (ha : a ≠ 0)
  (hφ : ∀ s x, ∀ l : Fin r, Tendsto (fun ε ↦ φ ε l s x) (𝓝[≠] 0) (𝓝 (φ₀ l s x)))
  (hψ : ∀ s x, ∀ m : Fin n, Tendsto (fun ε ↦ ψ ε m s x) (𝓝[≠] 0) (𝓝 (ψ₀ m s x)))
include hconn hconn₀ ha hφ hψ

/-- Global convergence of parallel transport along a joint orbit. -/
theorem tendsto_parallelTransport {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) :
    Tendsto (fun ε ↦ parallelTransport a (φ ε) (ψ ε) (s0, x0) (s1, x1))
      (𝓝[≠] 0) (𝓝 (parallelTransport a φ₀ ψ₀ (s0, x0) (s1, x1))) :=
  tendsto_parallelTransport_on (isJointAddShiftInvariant_univ a)
    (by simpa [isRankOneAddFlatConn_def] using hconn) (by rwa [isRankOneAddFlatConn_def] at hconn₀)
    ha (fun s x _ l ↦ hφ s x l) (fun s x _ m ↦ hψ s x m) (Set.mem_univ _) hp1
/-- Global convergence of the integral section `I(x^1)` to `I^{(0)}(x^1)`. -/
theorem tendsto_integralSection
    (hw : ∀ s x, Tendsto (fun ε ↦ w ε s x) (𝓝[≠] 0) (𝓝 (w₀ s x)))
    (k : ℕ) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) {x1 : Fin n → ℂ} (hx1 : x1 ∈ addOrbit a x0) :
    Tendsto (fun ε ↦ integralSection a k (φ ε) (ψ ε) (w ε) s0 x0 x1)
      (𝓝[≠] 0) (𝓝 (integralSection a k φ₀ ψ₀ w₀ s0 x0 x1)) :=
  tendsto_integralSection_on (isJointAddShiftInvariant_univ a)
    (by simpa [isRankOneAddFlatConn_def] using hconn) (by rwa [isRankOneAddFlatConn_def] at hconn₀)
    ha (fun s x _ l ↦ hφ s x l) (fun s x _ m ↦ hψ s x m) (fun s x _ ↦ hw s x) k
    (Set.mem_univ _) hx1
/-- Global convergence of the boundary error term `\tilde g_{l,m}(s^0; x^1)`. -/
theorem tendsto_tildeG (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) {x1 : Fin n → ℂ} (hx1 : x1 ∈ addOrbit a x0)
    (hL : ∀ x : Fin n → ℂ, ∀ m' : Fin n,
      Tendsto (fun ε ↦ (L ε m' x : V →L[ℂ] V)) (𝓝[≠] 0) (𝓝 (L₀ m' x : V →L[ℂ] V)))
    (hg : ∀ s x, ∀ l' : Fin r, ∀ m' : Fin n,
      Tendsto (fun ε ↦ g ε l' m' s x) (𝓝[≠] 0) (𝓝 (g₀ l' m' s x)))
    (k : ℕ) (l : Fin r) (m : Fin n) :
    Tendsto (fun ε ↦ tildeG a k (fun i y ↦ clmUnitToGL (L ε i y)) (φ ε) (ψ ε) (g ε) s0 x0 l m x1)
      (𝓝[≠] 0) (𝓝 (tildeG a k (fun i y ↦ clmUnitToGL (L₀ i y)) φ₀ ψ₀ g₀ s0 x0 l m x1)) :=
  tendsto_tildeG_on (isJointAddShiftInvariant_univ a)
    (by simpa [isRankOneAddFlatConn_def] using hconn) (by rwa [isRankOneAddFlatConn_def] at hconn₀)
    ha (fun s x _ l' ↦ hφ s x l') (fun s x _ m' ↦ hψ s x m') (Set.mem_univ _) hx1
    (fun x _ m' ↦ hL x m') (fun s x _ l' m' ↦ hg s x l' m') k l m
end TendstoGlobal

section LimitOn
variable (hD : IsJointAddShiftInvariant a D)
  (hconn : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), IsRankOneAddFlatConnOn a b D (φ ε) (ψ ε))
  (hIR : ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
    IsIntegralRepOn a b D (fun i y ↦ clmUnitToGL (L ε i y)) (φ ε) (ψ ε) (w ε) (g ε))
  (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a) {s0 : Fin r → ℂ} {x0 : Fin n → ℂ}
  (hp0 : (s0, x0) ∈ D)
  (hφ₀_ne : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, φ₀ l s x ≠ 0)
  (hψ₀_ne : ∀ s x, (s, x) ∈ D → ∀ i : Fin n, ψ₀ i s x ≠ 0)
  (hφ₀_mon : ∀ l : Fin r, rankOneMonodromyS a k φ₀ l s0 x0 = 1)
  (hw : ∀ s x, (s, x) ∈ D → Tendsto (fun ε ↦ w ε s x) (𝓝[≠] 0) (𝓝 (w₀ s x)))
  (hg : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, ∀ i : Fin n,
    Tendsto (fun ε ↦ g ε l i s x) (𝓝[≠] 0) (𝓝 (g₀ l i s x)))
include hD hconn hIR ha hb hp0 hφ₀_ne hψ₀_ne hφ₀_mon hw hg

/-- The limiting integral section `I^{(0)}` is a flat section of `(L_m^{(0)})` over
`\mathcal{O}_{x^0}` when the `ε = 0` scalar monodromies in the `s`-directions equal `1`. -/
theorem cyclotomicIntegralSection_flat_on
    (hL : ∀ x ∈ addOrbit a x0, ∀ m : Fin n,
      Tendsto (fun ε ↦ (L ε m x : V →L[ℂ] V)) (𝓝[≠] 0) (𝓝 (L₀ m x : V →L[ℂ] V)))
    (hφ : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, Tendsto (fun ε ↦ φ ε l s x) (𝓝[≠] 0) (𝓝 (φ₀ l s x)))
    (hψ : ∀ s x, (s, x) ∈ D → ∀ m : Fin n, Tendsto (fun ε ↦ ψ ε m s x) (𝓝[≠] 0) (𝓝 (ψ₀ m s x))) :
    IsAddFlatSectionOn a (addOrbit a x0) (fun m y ↦ clmUnitToGL (L₀ m y))
      (integralSection a k φ₀ ψ₀ w₀ s0 x0) := by
  have := nhdsWithin_zero_neBot
  have hconn₀ := isRankOneAddFlatConnOn_of_tendsto hD hb hconn hφ hψ hφ₀_ne hψ₀_ne
  rw [isAddFlatSectionOn_iff]; intro x1 hx1 m; rw [clmUnitToGL_apply]
  have hterm1 := tendsto_clm_apply (hL x1 hx1 m)
    (tendsto_integralSection_on hD hconn hconn₀ ha hφ hψ hw k hp0 hx1)
  have hterm2 : Tendsto (fun ε ↦ ∑ l : Fin r, (rankOneMonodromyS a k (φ ε) l s0 x0 - 1) •
      discreteIntegralFixed a k (φ ε) (ψ ε) s0 x0 l (g ε l m) x1) (𝓝[≠] 0) (𝓝 0) := by
    have hsum := tendsto_finsetSum Finset.univ fun l _ ↦ Tendsto.smul
      (by
        have hm := tendsto_rankOneMonodromyS_zero_order (a := a) k l s0 x0
          fun j ↦ hφ _ x0 (mem_D_addShift_s_nat hD hp0 l j.1) l
        simpa [hφ₀_mon l] using hm.sub (tendsto_const_nhds (x := (1 : ℂ))))
      (tendsto_discreteIntegralFixed_on hD hconn hconn₀ ha hφ hψ
        (fun s x hp ↦ hg s x hp l m) k l hp0 hx1)
    simpa using hsum
  refine tendsto_nhds_unique ((tendsto_integralSection_on hD hconn hconn₀ ha hφ hψ hw k hp0
    (addShift_mem_addOrbit hx1 m)).congr' ?_) (by simpa using hterm1.add hterm2)
  filter_upwards [hconn, hIR] with ε hε hIRε
  simpa [clmUnitToGL_apply] using integralSection_shift_on hD hε hIRε ha hb hp0 hx1 m

section EigenOn
variable (m : Fin n)
  (hL : ∀ x ∈ addOrbit a x0, ∀ i : Fin n,
    Tendsto (fun ε : ℂ ↦ ε⁻¹ • ((L ε i x : V →L[ℂ] V) - (L₀ i x : V →L[ℂ] V)))
      (𝓝[≠] 0) (𝓝 ((L₀ i x : V →L[ℂ] V) * X i x)))
  (hφ : ∀ s x, (s, x) ∈ D → ∀ l : Fin r,
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (φ ε l s x - φ₀ l s x)) (𝓝[≠] 0) (𝓝 (φ₀ l s x * ξ l s x)))
  (hψ : ∀ s x, (s, x) ∈ D → ∀ i : Fin n,
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (ψ ε i s x - ψ₀ i s x)) (𝓝[≠] 0) (𝓝 (ψ₀ i s x * ζ i s x)))
  (hψ₀_mon : rankOneMonodromyX a k ψ₀ m s0 x0 = 1)
include m hL hφ hψ hψ₀_mon

/-- Action of `\tilde X_m(x^1)` on `I^{(0)}(x^1)` with boundary terms on `D`. -/
theorem cyclotomicHamiltonian_integralSection_on {x1 : Fin n → ℂ} (hx1 : x1 ∈ addOrbit a x0)
    (hL₀_mon : clmAddMonodromy a k L₀ m x1 = 1) :
    cyclotomicHamiltonian a k L₀ X m x1 (integralSection a k φ₀ ψ₀ w₀ s0 x0 x1) =
      rankOneLogMonodromyX a k ζ m s0 x0 • integralSection a k φ₀ ψ₀ w₀ s0 x0 x1 -
        ∑ l : Fin r, rankOneLogMonodromyS a k ξ l s0 x0 •
          tildeG a k (fun i y ↦ clmUnitToGL (L₀ i y)) φ₀ ψ₀ g₀ s0 x0 l m x1 := by
  have := nhdsWithin_zero_neBot
  have hL0 := fun x hx i ↦ tendsto_of_tendsto_inv_smul_sub (hL x hx i)
  have hφ0 := fun s x hp l ↦ tendsto_of_tendsto_inv_mul_sub (hφ s x hp l)
  have hψ0 := fun s x hp i ↦ tendsto_of_tendsto_inv_mul_sub (hψ s x hp i)
  have hconn₀ := isRankOneAddFlatConnOn_of_tendsto hD hb hconn hφ0 hψ0 hφ₀_ne hψ₀_ne
  have hI := tendsto_integralSection_on hD hconn hconn₀ ha hφ0 hψ0 hw k hp0 hx1
  have hLHS := tendsto_clm_apply (tendsto_clmAddMonodromy_eq_one (a := a) k m x1
    (fun j ↦ hL _ (by simpa using addShift_int_mem_addOrbit hx1 m j.1) m) hL₀_mon) hI
  have hRHS1 := (tendsto_rankOneMonodromyX_eq_one (a := a) k m s0 x0
    (fun j ↦ hψ s0 _ (mem_D_addShift_x_nat hD hp0 m j.1) m) hψ₀_mon).smul hI
  have hRHS2 := tendsto_finsetSum Finset.univ fun l _ ↦
    (tendsto_rankOneMonodromyS_eq_one (a := a) k l s0 x0
      (fun j ↦ hφ _ x0 (mem_D_addShift_s_nat hD hp0 l j.1) l) (hφ₀_mon l)).smul
    (tendsto_tildeG_on hD hconn hconn₀ ha hφ0 hψ0 hp0 hx1 hL0 hg k l m)
  refine tendsto_nhds_unique (hLHS.congr' ?_) (hRHS1.sub hRHS2)
  filter_upwards [hconn, hIR] with ε hε hIRε
  have hmon := addMonodromy_integralSection_on hD hε hIRε ha hb hp0 hx1 m
  rw [← clmUnitToGL_clmAddMonodromy, clmUnitToGL_apply] at hmon
  change ε⁻¹ • ((clmAddMonodromy a k (L ε) m x1 : V →L[ℂ] V)
      (integralSection a k (φ ε) (ψ ε) (w ε) s0 x0 x1) -
      integralSection a k (φ ε) (ψ ε) (w ε) s0 x0 x1) = _
  rw [hmon, sub_right_comm, smul_sub, Finset.smul_sum]
  congr 1
  · rw [mul_sub, mul_one, sub_smul, smul_sub, smul_smul]
  · exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul]
/-- Under the cyclotomic BAE, `I^{(0)}` is an eigensection of `\tilde X_m` on `D`. -/
theorem cyclotomicHamiltonian_eigen_on {x1 : Fin n → ℂ} (hx1 : x1 ∈ addOrbit a x0)
    (hL₀_mon : clmAddMonodromy a k L₀ m x1 = 1) (hbae : SatisfiesCyclotomicBAE a k ξ s0 x0) :
    cyclotomicHamiltonian a k L₀ X m x1 (integralSection a k φ₀ ψ₀ w₀ s0 x0 x1) =
      rankOneLogMonodromyX a k ζ m s0 x0 • integralSection a k φ₀ ψ₀ w₀ s0 x0 x1 := by
  rw [cyclotomicHamiltonian_integralSection_on hD hconn hIR ha hb hp0 hφ₀_ne hψ₀_ne hφ₀_mon hw hg
    m hL hφ hψ hψ₀_mon hx1 hL₀_mon]
  simp [(satisfiesCyclotomicBAE_iff a k ξ s0 x0).mp hbae]
/-- At `x^0`, `I^{(0)}(x^0)` is an eigenvector of `\tilde X_m(x^0)` on `D`. -/
theorem cyclotomicHamiltonian_eigen_at_base_on (hL₀_mon : clmAddMonodromy a k L₀ m x0 = 1)
    (hbae : SatisfiesCyclotomicBAE a k ξ s0 x0) :
    cyclotomicHamiltonian a k L₀ X m x0 (integralSection a k φ₀ ψ₀ w₀ s0 x0 x0) =
      rankOneLogMonodromyX a k ζ m s0 x0 • integralSection a k φ₀ ψ₀ w₀ s0 x0 x0 :=
  cyclotomicHamiltonian_eigen_on hD hconn hIR ha hb hp0 hφ₀_ne hψ₀_ne hφ₀_mon hw hg m hL hφ hψ
    hψ₀_mon (mem_addOrbit_self a x0) hL₀_mon hbae
end EigenOn
end LimitOn

section LimitGlobal
variable (hconn : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), IsRankOneAddFlatConn a b (φ ε) (ψ ε))
  (hIR : ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
    IsIntegralRep a b (fun i y ↦ clmUnitToGL (L ε i y)) (φ ε) (ψ ε) (w ε) (g ε))
  (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ)
  (hφ₀_ne : ∀ s x, ∀ l : Fin r, φ₀ l s x ≠ 0) (hψ₀_ne : ∀ s x, ∀ i : Fin n, ψ₀ i s x ≠ 0)
  (hφ₀_mon : ∀ l : Fin r, rankOneMonodromyS a k φ₀ l s0 x0 = 1)
  (hw : ∀ s x, Tendsto (fun ε ↦ w ε s x) (𝓝[≠] 0) (𝓝 (w₀ s x)))
  (hg : ∀ s x, ∀ l : Fin r, ∀ i : Fin n,
    Tendsto (fun ε ↦ g ε l i s x) (𝓝[≠] 0) (𝓝 (g₀ l i s x)))
include hconn hIR ha hb s0 x0 hφ₀_ne hψ₀_ne hφ₀_mon hw hg

/-- Global flat-section limit theorem for `I^{(0)}`. -/
theorem cyclotomicIntegralSection_flat
    (hL : ∀ x : Fin n → ℂ, ∀ m : Fin n,
      Tendsto (fun ε ↦ (L ε m x : V →L[ℂ] V)) (𝓝[≠] 0) (𝓝 (L₀ m x : V →L[ℂ] V)))
    (hφ : ∀ s x, ∀ l : Fin r, Tendsto (fun ε ↦ φ ε l s x) (𝓝[≠] 0) (𝓝 (φ₀ l s x)))
    (hψ : ∀ s x, ∀ m : Fin n, Tendsto (fun ε ↦ ψ ε m s x) (𝓝[≠] 0) (𝓝 (ψ₀ m s x))) :
    IsAddFlatSectionOn a (addOrbit a x0) (fun m y ↦ clmUnitToGL (L₀ m y))
      (integralSection a k φ₀ ψ₀ w₀ s0 x0) :=
  cyclotomicIntegralSection_flat_on (isJointAddShiftInvariant_univ a)
    (by simpa [isRankOneAddFlatConn_def] using hconn) (by simpa [isIntegralRep_def] using hIR)
    ha hb (Set.mem_univ _) (fun s x _ l ↦ hφ₀_ne s x l) (fun s x _ i ↦ hψ₀_ne s x i) hφ₀_mon
    (fun s x _ ↦ hw s x) (fun s x _ l i ↦ hg s x l i) (fun x _ m ↦ hL x m)
    (fun s x _ l ↦ hφ s x l) (fun s x _ m ↦ hψ s x m)

section EigenGlobal
variable (m : Fin n)
  (hL : ∀ x : Fin n → ℂ, ∀ i : Fin n,
    Tendsto (fun ε : ℂ ↦ ε⁻¹ • ((L ε i x : V →L[ℂ] V) - (L₀ i x : V →L[ℂ] V)))
      (𝓝[≠] 0) (𝓝 ((L₀ i x : V →L[ℂ] V) * X i x)))
  (hφ : ∀ s x, ∀ l : Fin r,
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (φ ε l s x - φ₀ l s x)) (𝓝[≠] 0) (𝓝 (φ₀ l s x * ξ l s x)))
  (hψ : ∀ s x, ∀ i : Fin n,
    Tendsto (fun ε : ℂ ↦ ε⁻¹ * (ψ ε i s x - ψ₀ i s x)) (𝓝[≠] 0) (𝓝 (ψ₀ i s x * ζ i s x)))
  (hψ₀_mon : rankOneMonodromyX a k ψ₀ m s0 x0 = 1)
include m hL hφ hψ hψ₀_mon

/-- Global action of `\tilde X_m(x^1)` on `I^{(0)}(x^1)` with boundary terms. -/
theorem cyclotomicHamiltonian_integralSection {x1 : Fin n → ℂ} (hx1 : x1 ∈ addOrbit a x0)
    (hL₀_mon : clmAddMonodromy a k L₀ m x1 = 1) :
    cyclotomicHamiltonian a k L₀ X m x1 (integralSection a k φ₀ ψ₀ w₀ s0 x0 x1) =
      rankOneLogMonodromyX a k ζ m s0 x0 • integralSection a k φ₀ ψ₀ w₀ s0 x0 x1 -
        ∑ l : Fin r, rankOneLogMonodromyS a k ξ l s0 x0 •
          tildeG a k (fun i y ↦ clmUnitToGL (L₀ i y)) φ₀ ψ₀ g₀ s0 x0 l m x1 :=
  cyclotomicHamiltonian_integralSection_on (isJointAddShiftInvariant_univ a)
    (by simpa [isRankOneAddFlatConn_def] using hconn) (by simpa [isIntegralRep_def] using hIR)
    ha hb (Set.mem_univ _) (fun s x _ l ↦ hφ₀_ne s x l) (fun s x _ i ↦ hψ₀_ne s x i) hφ₀_mon
    (fun s x _ ↦ hw s x) (fun s x _ l i ↦ hg s x l i) m (fun x _ i ↦ hL x i)
    (fun s x _ l ↦ hφ s x l) (fun s x _ i ↦ hψ s x i) hψ₀_mon hx1 hL₀_mon
/-- Global eigensection theorem for the cyclotomic Hamiltonians under the cyclotomic BAE. -/
theorem cyclotomicHamiltonian_eigen {x1 : Fin n → ℂ} (hx1 : x1 ∈ addOrbit a x0)
    (hL₀_mon : clmAddMonodromy a k L₀ m x1 = 1) (hbae : SatisfiesCyclotomicBAE a k ξ s0 x0) :
    cyclotomicHamiltonian a k L₀ X m x1 (integralSection a k φ₀ ψ₀ w₀ s0 x0 x1) =
      rankOneLogMonodromyX a k ζ m s0 x0 • integralSection a k φ₀ ψ₀ w₀ s0 x0 x1 := by
  rw [cyclotomicHamiltonian_integralSection hconn hIR ha hb s0 x0 hφ₀_ne hψ₀_ne hφ₀_mon hw hg m
    hL hφ hψ hψ₀_mon hx1 hL₀_mon]
  simp [(satisfiesCyclotomicBAE_iff a k ξ s0 x0).mp hbae]
/-- Global basepoint eigenvector corollary for cyclotomic Hamiltonians. -/
theorem cyclotomicHamiltonian_eigen_at_base (hL₀_mon : clmAddMonodromy a k L₀ m x0 = 1)
    (hbae : SatisfiesCyclotomicBAE a k ξ s0 x0) :
    cyclotomicHamiltonian a k L₀ X m x0 (integralSection a k φ₀ ψ₀ w₀ s0 x0 x0) =
      rankOneLogMonodromyX a k ζ m s0 x0 • integralSection a k φ₀ ψ₀ w₀ s0 x0 x0 :=
  cyclotomicHamiltonian_eigen hconn hIR ha hb s0 x0 hφ₀_ne hψ₀_ne hφ₀_mon hw hg m hL hφ hψ hψ₀_mon
    (mem_addOrbit_self a x0) hL₀_mon hbae
end EigenGlobal
end LimitGlobal
end CyclotomicLimitTheorems
end CyclotomicHamiltonians

section PeriodicSolutions
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {r n : ℕ}

/-- A `b`-periodic nonvanishing master function `F(s; x)` trivializing a rank-`1` additive
connection `(φ, ψ)` on a domain `D`. -/
structure IsAddMasterFunOn (a b : ℂ) (D : Set ((Fin r → ℂ) × (Fin n → ℂ)))
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (F : (Fin r → ℂ) → (Fin n → ℂ) → ℂ) : Prop where
  /-- Nonvanishing of `F` on `D`. -/
  F_ne_zero : ∀ s x, (s, x) ∈ D → F s x ≠ 0
  /-- `b`-periodicity of `F` in each `s`-coordinate on `D`. -/
  F_per_s : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, F (addShift s l b) x = F s x
  /-- `b`-periodicity of `F` in each `x`-coordinate on `D`. -/
  F_per_x : ∀ s x, (s, x) ∈ D → ∀ m : Fin n, F s (addShift x m b) = F s x
  /-- Ratio relation `\phi_l(s; x) = F(s_l + a; x) / F(s; x)` on `D`. -/
  phi_eq : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, φ l s x = F (addShift s l a) x / F s x
  /-- Ratio relation `\psi_m(s; x) = F(s; x_m + a) / F(s; x)` on `D`. -/
  psi_eq : ∀ s x, (s, x) ∈ D → ∀ m : Fin n, ψ m s x = F s (addShift x m a) / F s x
theorem isAddMasterFunOn_iff (a b : ℂ) (D : Set ((Fin r → ℂ) × (Fin n → ℂ)))
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (F : (Fin r → ℂ) → (Fin n → ℂ) → ℂ) :
    IsAddMasterFunOn a b D φ ψ F ↔
      (∀ s x, (s, x) ∈ D → F s x ≠ 0) ∧
      (∀ s x, (s, x) ∈ D → ∀ l : Fin r, F (addShift s l b) x = F s x) ∧
      (∀ s x, (s, x) ∈ D → ∀ m : Fin n, F s (addShift x m b) = F s x) ∧
      (∀ s x, (s, x) ∈ D → ∀ l : Fin r, φ l s x = F (addShift s l a) x / F s x) ∧
      (∀ s x, (s, x) ∈ D → ∀ m : Fin n, ψ m s x = F s (addShift x m a) / F s x) :=
  ⟨fun h ↦ ⟨h.F_ne_zero, h.F_per_s, h.F_per_x, h.phi_eq, h.psi_eq⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
/-- Global `b`-periodic master function for a rank-`1` additive connection. -/
def IsAddMasterFun (a b : ℂ) (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (F : (Fin r → ℂ) → (Fin n → ℂ) → ℂ) : Prop :=
  IsAddMasterFunOn a b Set.univ φ ψ F
theorem isAddMasterFun_def :
    @IsAddMasterFun r n = fun a b φ ψ F ↦ IsAddMasterFunOn a b Set.univ φ ψ F := by rfl
theorem isAddMasterFun_iff (a b : ℂ) (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (F : (Fin r → ℂ) → (Fin n → ℂ) → ℂ) :
    IsAddMasterFun a b φ ψ F ↔
      (∀ s x, F s x ≠ 0) ∧ (∀ s x, ∀ l : Fin r, F (addShift s l b) x = F s x) ∧
      (∀ s x, ∀ m : Fin n, F s (addShift x m b) = F s x) ∧
      (∀ s x, ∀ l : Fin r, φ l s x = F (addShift s l a) x / F s x) ∧
      (∀ s x, ∀ m : Fin n, ψ m s x = F s (addShift x m a) / F s x) := by
  simp [IsAddMasterFun, isAddMasterFunOn_iff]
/-- Periodic section `J(s; x) = \sum_{j_1,\dots,j_r=0}^{k-1} F(s + j a; x) w(s + j a; x)`. -/
def periodicSection (a : ℂ) (k : ℕ) (w : (Fin r → ℂ) → (Fin n → ℂ) → V)
    (F : (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (s : Fin r → ℂ) (x : Fin n → ℂ) : V :=
  ∑ j : Fin r → Fin k,
    F (fun i ↦ s i + ((j i : ℕ) : ℂ) * a) x • w (fun i ↦ s i + ((j i : ℕ) : ℂ) * a) x
theorem periodicSection_apply (a : ℂ) (k : ℕ) (w : (Fin r → ℂ) → (Fin n → ℂ) → V)
    (F : (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    periodicSection a k w F s x = ∑ j : Fin r → Fin k,
      F (fun i ↦ s i + ((j i : ℕ) : ℂ) * a) x • w (fun i ↦ s i + ((j i : ℕ) : ℂ) * a) x := by rfl

private lemma prod_range_div_telescope (G : ℕ → ℂ) (hG : ∀ j, G j ≠ 0) (k : ℕ) :
    ∏ j ∈ Finset.range k, G (j + 1) / G j = G k / G 0 := by
  induction k with
  | zero => simp [div_self (hG 0)]
  | succ k ih => rw [Finset.prod_range_succ, ih, mul_comm, div_mul_div_cancel₀ (hG k)]

private lemma isRankOneAddFlatConnOn_zero_of_master {a b : ℂ}
    {D : Set ((Fin r → ℂ) × (Fin n → ℂ))} {φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
    {ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ} {F : (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
    (hD : IsJointAddShiftInvariant a D) (hF : IsAddMasterFunOn a b D φ ψ F) :
    IsRankOneAddFlatConnOn a 0 D φ ψ := by
  refine ⟨fun s x hp l ↦ ?_, fun s x hp m ↦ ?_, by simp, by simp, by simp, by simp,
    fun s x hp l i ↦ ?_, fun s x hp m j ↦ ?_, fun s x hp i m ↦ ?_⟩
  · have hD' := (isJointAddShiftInvariant_iff a D).mp hD (s, x) hp
    rw [hF.phi_eq s x hp l]; exact div_ne_zero (hF.F_ne_zero _ x (hD'.1 l).1) (hF.F_ne_zero s x hp)
  · have hD' := (isJointAddShiftInvariant_iff a D).mp hD (s, x) hp
    rw [hF.psi_eq s x hp m]; exact div_ne_zero (hF.F_ne_zero s _ (hD'.2 m).1) (hF.F_ne_zero s x hp)
  · have hD' := (isJointAddShiftInvariant_iff a D).mp hD (s, x) hp
    rw [hF.phi_eq _ x (hD'.1 i).1 l, hF.phi_eq s x hp i, hF.phi_eq _ x (hD'.1 l).1 i,
      hF.phi_eq s x hp l, div_mul_div_cancel₀ (hF.F_ne_zero _ x (hD'.1 i).1),
      div_mul_div_cancel₀ (hF.F_ne_zero _ x (hD'.1 l).1)]
    rcases eq_or_ne l i with rfl | hne; · rfl
    · rw [addShift_comm s hne.symm]
  · have hD' := (isJointAddShiftInvariant_iff a D).mp hD (s, x) hp
    rw [hF.psi_eq s _ (hD'.2 j).1 m, hF.psi_eq s x hp j, hF.psi_eq s _ (hD'.2 m).1 j,
      hF.psi_eq s x hp m, div_mul_div_cancel₀ (hF.F_ne_zero s _ (hD'.2 j).1),
      div_mul_div_cancel₀ (hF.F_ne_zero s _ (hD'.2 m).1)]
    rcases eq_or_ne m j with rfl | hne; · rfl
    · rw [addShift_comm x hne.symm]
  · have hD' := (isJointAddShiftInvariant_iff a D).mp hD (s, x) hp
    rw [hF.psi_eq _ x (hD'.1 i).1 m, hF.phi_eq s x hp i, hF.phi_eq s _ (hD'.2 m).1 i,
      hF.psi_eq s x hp m, div_mul_div_cancel₀ (hF.F_ne_zero _ x (hD'.1 i).1),
      div_mul_div_cancel₀ (hF.F_ne_zero s _ (hD'.2 m).1)]

omit [Module ℂ V] in
private lemma sum_grid_shift_sub_eq_zero {a b : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
    (hD : IsJointAddShiftInvariant a D) {k : ℕ} (hb : b = (k : ℂ) * a) (l : Fin r)
    {s : Fin r → ℂ} {x : Fin n → ℂ} (hp : (s, x) ∈ D) {H : (Fin r → ℂ) → V}
    (hH : ∀ s', (s', x) ∈ D → H (addShift s' l b) = H s') :
    ∑ j : Fin r → Fin k, (H (addShift (fun i ↦ s i + ((j i : ℕ) : ℂ) * a) l a) -
      H (fun i ↦ s i + ((j i : ℕ) : ℂ) * a)) = 0 := by
  let e := (Equiv.funSplitAt l (Fin k)).symm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let s' : Fin r → ℂ := fun i ↦ if hi : i = l then s i else s i + ((j ⟨i, hi⟩ : ℕ) : ℂ) * a
  have hs'D : (s', x) ∈ D := addJointOrbit_subset hD hp ((mem_addJointOrbit_iff a s x _).mpr
    ⟨(mem_addOrbit_iff a s _).mpr ⟨fun i ↦ if hi : i = l then 0 else (j ⟨i, hi⟩ : ℕ),
      funext fun i ↦ by by_cases hi : i = l <;> simp [s', hi]⟩, mem_addOrbit_self a x⟩)
  have hpt : ∀ t : Fin k, (fun i ↦ s i + ((e (t, j) i : ℕ) : ℂ) * a) =
      addShift s' l ((t.1 : ℂ) * a) := fun t ↦ funext fun i ↦ by
    by_cases hi : i = l
    · subst hi; simp [e, s']
    · simp [e, s', hi]
  have hcongr : ∑ t : Fin k, (H (addShift (fun i ↦ s i + ((e (t, j) i : ℕ) : ℂ) * a) l a) -
      H (fun i ↦ s i + ((e (t, j) i : ℕ) : ℂ) * a)) =
      ∑ t : Fin k, (H (addShift s' l (((t.1 + 1 : ℕ) : ℂ) * a)) -
        H (addShift s' l ((t.1 : ℂ) * a))) := Finset.sum_congr rfl fun t _ ↦ by
    rw [hpt t, addShift_addShift_same, show (t.1 : ℂ) * a + a = ((t.1 + 1 : ℕ) : ℂ) * a by
      push_cast; ring]
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun t ↦ H (addShift s' l (((t + 1 : ℕ) : ℂ) * a)) -
    H (addShift s' l ((t : ℂ) * a))) k,
    Finset.sum_range_sub (fun t ↦ H (addShift s' l ((t : ℂ) * a))) k, ← hb,
    Nat.cast_zero, zero_mul, addShift_zero, hH s' hs'D, sub_self]

section MasterFunProps
variable {a b : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
  {L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V}
  {φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ} {ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
  {F : (Fin r → ℂ) → (Fin n → ℂ) → ℂ} {w : (Fin r → ℂ) → (Fin n → ℂ) → V}
  {g : Fin r → Fin n → (Fin r → ℂ) → (Fin n → ℂ) → V}

section MasterOn
variable (hD : IsJointAddShiftInvariant a D) (hF : IsAddMasterFunOn a b D φ ψ F)
include hD hF

/-- A `b`-periodic master function defines a `k`-resonant `b`-periodic rank-`1` flat connection. -/
theorem IsAddMasterFunOn.isRankOneAddFlatConnOn {k : ℕ} (hb : b = (k : ℂ) * a) :
    IsRankOneAddFlatConnOn a b D φ ψ := by
  have h0 := isRankOneAddFlatConnOn_zero_of_master hD hF
  refine ⟨h0.phi_ne_zero, h0.psi_ne_zero, fun s x hp l i ↦ ?_, fun s x hp l m ↦ ?_,
    fun s x hp m i ↦ ?_, fun s x hp m j ↦ ?_, h0.phi_phi, h0.psi_psi, h0.psi_phi⟩
  · have hD' := (isJointAddShiftInvariant_iff a D).mp hD (s, x) hp
    rw [hF.phi_eq _ x (hb ▸ mem_D_addShift_s_nat hD hp i k) l, hF.phi_eq s x hp l,
      hF.F_per_s s x hp i]
    rcases eq_or_ne l i with rfl | hne
    · rw [addShift_addShift_same, add_comm, ← addShift_addShift_same,
        hF.F_per_s _ x (hD'.1 l).1 l]
    · rw [addShift_comm s hne.symm, hF.F_per_s _ x (hD'.1 l).1 i]
  · have hD' := (isJointAddShiftInvariant_iff a D).mp hD (s, x) hp
    rw [hF.phi_eq s _ (hb ▸ mem_D_addShift_x_nat hD hp m k) l, hF.phi_eq s x hp l,
      hF.F_per_x _ x (hD'.1 l).1 m, hF.F_per_x s x hp m]
  · have hD' := (isJointAddShiftInvariant_iff a D).mp hD (s, x) hp
    rw [hF.psi_eq _ x (hb ▸ mem_D_addShift_s_nat hD hp i k) m, hF.psi_eq s x hp m,
      hF.F_per_s s _ (hD'.2 m).1 i, hF.F_per_s s x hp i]
  · have hD' := (isJointAddShiftInvariant_iff a D).mp hD (s, x) hp
    rw [hF.psi_eq s _ (hb ▸ mem_D_addShift_x_nat hD hp j k) m, hF.psi_eq s x hp m,
      hF.F_per_x s x hp j]
    rcases eq_or_ne m j with rfl | hne
    · rw [addShift_addShift_same, add_comm, ← addShift_addShift_same,
        hF.F_per_x s _ (hD'.2 m).1 m]
    · rw [addShift_comm x hne.symm, hF.F_per_x s _ (hD'.2 m).1 j]

/-- A master function forces `\tilde \phi_l(s; x) = 1` on `D`. -/
theorem rankOneMonodromyS_eq_one_of_master_on {k : ℕ} (hb : b = (k : ℂ) * a) (l : Fin r)
    {s : Fin r → ℂ} {x : Fin n → ℂ} (hp : (s, x) ∈ D) : rankOneMonodromyS a k φ l s x = 1 := by
  rw [rankOneMonodromyS_apply, Finset.prod_congr rfl fun j _ ↦ by
    rw [hF.phi_eq _ x (mem_D_addShift_s_nat hD hp l j) l, addShift_addShift_same,
      show (j : ℂ) * a + a = ((j + 1 : ℕ) : ℂ) * a by push_cast; ring],
    prod_range_div_telescope (fun j ↦ F (addShift s l ((j : ℂ) * a)) x)
      (fun j ↦ hF.F_ne_zero _ x (mem_D_addShift_s_nat hD hp l j)) k, ← hb,
    Nat.cast_zero, zero_mul, addShift_zero, hF.F_per_s s x hp l, div_self (hF.F_ne_zero s x hp)]

/-- A master function forces `\tilde \psi_m(s; x) = 1` on `D`. -/
theorem rankOneMonodromyX_eq_one_of_master_on {k : ℕ} (hb : b = (k : ℂ) * a) (m : Fin n)
    {s : Fin r → ℂ} {x : Fin n → ℂ} (hp : (s, x) ∈ D) : rankOneMonodromyX a k ψ m s x = 1 := by
  rw [rankOneMonodromyX_apply, Finset.prod_congr rfl fun j _ ↦ by
    rw [hF.psi_eq s _ (mem_D_addShift_x_nat hD hp m j) m, addShift_addShift_same,
      show (j : ℂ) * a + a = ((j + 1 : ℕ) : ℂ) * a by push_cast; ring],
    prod_range_div_telescope (fun j ↦ F s (addShift x m ((j : ℂ) * a)))
      (fun j ↦ hF.F_ne_zero s _ (mem_D_addShift_x_nat hD hp m j)) k, ← hb,
    Nat.cast_zero, zero_mul, addShift_zero, hF.F_per_x s x hp m, div_self (hF.F_ne_zero s x hp)]

/-- Every point of `D` satisfies the Bethe ansatz equations when a master function exists. -/
theorem satisfiesAddBAE_of_master_on {k : ℕ} (hb : b = (k : ℂ) * a) {s : Fin r → ℂ}
    {x : Fin n → ℂ} (hp : (s, x) ∈ D) : SatisfiesAddBAE a k φ s x :=
  (satisfiesAddBAE_iff a k φ s x).mpr fun l ↦ rankOneMonodromyS_eq_one_of_master_on hD hF hb l hp

/-- Parallel transport of a connection with master function `F` equals
`F(s^1; x^1) / F(s^0; x^0)` on `D`. -/
theorem parallelTransport_eq_div_of_master_on (ha : a ≠ 0) {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ D) (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) :
    parallelTransport a φ ψ (s0, x0) (s1, x1) = F s1 x1 / F s0 x0 := by
  have hconn0 := isRankOneAddFlatConnOn_zero_of_master hD hF
  let S : Set ((Fin r → ℂ) × (Fin n → ℂ)) :=
    { p | p ∈ addJointOrbit a s0 x0 ∧ parallelTransport a φ ψ (s0, x0) p = F p.1 p.2 / F s0 x0 }
  have hS : IsJointAddShiftInvariant a S := by
    rw [isJointAddShiftInvariant_iff]; rintro ⟨s, x⟩ ⟨horb, hpt⟩
    have hp := addJointOrbit_subset hD hp0 horb
    have hD' := (isJointAddShiftInvariant_iff a D).mp hD (s, x) hp
    have hO := (isJointAddShiftInvariant_iff a _).mp
      (isJointAddShiftInvariant_addJointOrbit a s0 x0) (s, x) horb
    refine ⟨fun l ↦ ⟨⟨(hO.1 l).1, ?_⟩, ⟨(hO.1 l).2, ?_⟩⟩,
      fun m ↦ ⟨⟨(hO.2 m).1, ?_⟩, ⟨(hO.2 m).2, ?_⟩⟩⟩
    · rw [parallelTransport_step_s_on hD hconn0 ha hp0 horb l, hF.phi_eq s x hp l, hpt,
        div_mul_div_cancel₀ (hF.F_ne_zero s x hp)]
    · have hs := parallelTransport_step_s_on hD hconn0 ha hp0 (hO.1 l).2 l
      simp only [addShift_addShift_same, neg_add_cancel, addShift_zero, hpt,
        hF.phi_eq _ x (hD'.1 l).2 l] at hs
      exact mul_left_cancel₀ (div_ne_zero (hF.F_ne_zero s x hp) (hF.F_ne_zero _ x (hD'.1 l).2))
        (by rw [← hs, div_mul_div_cancel₀ (hF.F_ne_zero _ x (hD'.1 l).2)])
    · rw [parallelTransport_step_x_on hD hconn0 ha hp0 horb m, hF.psi_eq s x hp m, hpt,
        div_mul_div_cancel₀ (hF.F_ne_zero s x hp)]
    · have hs := parallelTransport_step_x_on hD hconn0 ha hp0 (hO.2 m).2 m
      simp only [addShift_addShift_same, neg_add_cancel, addShift_zero, hpt,
        hF.psi_eq s _ (hD'.2 m).2 m] at hs
      exact mul_left_cancel₀ (div_ne_zero (hF.F_ne_zero s x hp) (hF.F_ne_zero s _ (hD'.2 m).2))
        (by rw [← hs, div_mul_div_cancel₀ (hF.F_ne_zero s _ (hD'.2 m).2)])
  exact (addJointOrbit_subset hS ⟨mem_addJointOrbit_self a s0 x0,
    by rw [parallelTransport_self ha, div_self (hF.F_ne_zero s0 x0 hp0)]⟩ hp1).2

/-- Relation `I(x^1) = F(s^0; x^0)^{-1} \cdot J(s^0; x^1)` on `D`. -/
theorem integralSection_eq_periodicSection_div_on (ha : a ≠ 0) (k : ℕ)
    (w : (Fin r → ℂ) → (Fin n → ℂ) → V) {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ D) (hx1 : x1 ∈ addOrbit a x0) :
    integralSection a k φ ψ w s0 x0 x1 = (F s0 x0)⁻¹ • periodicSection a k w F s0 x1 := by
  rw [integralSection_apply, discreteIntegral_apply, periodicSection_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [parallelTransport_eq_div_of_master_on hD hF ha hp0 (gridPt_mem_jointOrbit a s0 hx1 j),
    div_eq_inv_mul, mul_smul]

/-- `b`-periodicity of `J(s; x)` in each variable `x_m` on `D`. -/
theorem periodicSection_per_x_on
    (hw : ∀ s' x', (s', x') ∈ D → ∀ m' : Fin n, w s' (addShift x' m' b) = w s' x')
    (k : ℕ) {s : Fin r → ℂ} {x : Fin n → ℂ} (hp : (s, x) ∈ D) (m : Fin n) :
    periodicSection a k w F s (addShift x m b) = periodicSection a k w F s x := by
  rw [periodicSection_apply, periodicSection_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem := addJointOrbit_subset hD hp (gridPt_mem_jointOrbit a s (mem_addOrbit_self a x) j)
  rw [hF.F_per_x _ x hmem m, hw _ x hmem m]

/-- Flatness relation `J(s; x_m + a) = L_m(x) J(s; x)` on `D`. -/
theorem periodicSection_shift_x_on (hIR : IsIntegralRepOn a b D L φ ψ w g)
    {k : ℕ} (hb : b = (k : ℂ) * a) {s : Fin r → ℂ} {x : Fin n → ℂ} (hp : (s, x) ∈ D) (m : Fin n) :
    periodicSection a k w F s (addShift x m a) =
      (L m x : V →ₗ[ℂ] V) (periodicSection a k w F s x) := by
  have hzero : (∑ l : Fin r, ∑ j : Fin r → Fin k,
      F (fun i ↦ s i + ((j i : ℕ) : ℂ) * a) x •
        (φ l (fun i ↦ s i + ((j i : ℕ) : ℂ) * a) x •
            g l m (addShift (fun i ↦ s i + ((j i : ℕ) : ℂ) * a) l a) x -
          g l m (fun i ↦ s i + ((j i : ℕ) : ℂ) * a) x)) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      rw [← sum_grid_shift_sub_eq_zero hD hb l hp (H := fun s' ↦ F s' x • g l m s' x)
        fun s' hs' ↦ by rw [hF.F_per_s s' x hs' l, hIR.g_per_s s' x hs' l l m]]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem := addJointOrbit_subset hD hp (gridPt_mem_jointOrbit a s (mem_addOrbit_self a x) j)
      rw [smul_sub, smul_smul, hF.phi_eq _ x hmem l, mul_div_cancel₀ _ (hF.F_ne_zero _ x hmem)]
  rw [periodicSection_apply, periodicSection_apply, map_sum,
    ← add_zero (∑ j : Fin r → Fin k, (L m x : V →ₗ[ℂ] V) _), ← hzero, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let s' : Fin r → ℂ := fun i ↦ s i + ((j i : ℕ) : ℂ) * a
  have hmem : (s', x) ∈ D :=
    addJointOrbit_subset hD hp (gridPt_mem_jointOrbit a s (mem_addOrbit_self a x) j)
  have heq := congrArg (F s' x • ·) (hIR.eq s' x hmem m)
  rw [smul_smul, hF.psi_eq s' x hmem m, mul_div_cancel₀ _ (hF.F_ne_zero s' x hmem), smul_add,
    ← map_smul, Finset.smul_sum] at heq; exact heq

/-- For fixed `s`, `J(s; ·)` is a flat section of `(L_m)` on `{ x | (s, x) ∈ D }`. -/
theorem periodicSection_flat_on (hIR : IsIntegralRepOn a b D L φ ψ w g)
    {k : ℕ} (hb : b = (k : ℂ) * a) (s : Fin r → ℂ) :
    IsAddFlatSectionOn a { x | (s, x) ∈ D } L (periodicSection a k w F s) :=
  (isAddFlatSectionOn_iff a _ L _).mpr fun _ hx m ↦ periodicSection_shift_x_on hD hF hIR hb hx m

/-- `a`-periodicity of `J(s; x)` in each variable `s_l` on `D`. -/
theorem periodicSection_shift_s_on
    (hw : ∀ s' x', (s', x') ∈ D → ∀ l' : Fin r, w (addShift s' l' b) x' = w s' x')
    {k : ℕ} (hb : b = (k : ℂ) * a) {s : Fin r → ℂ} {x : Fin n → ℂ} (hp : (s, x) ∈ D) (l : Fin r) :
    periodicSection a k w F (addShift s l a) x = periodicSection a k w F s x := by
  apply sub_eq_zero.mp; rw [periodicSection_apply, periodicSection_apply, ← Finset.sum_sub_distrib,
    ← sum_grid_shift_sub_eq_zero hD hb l hp (H := fun s' ↦ F s' x • w s' x)
      fun s' hs' ↦ by rw [hF.F_per_s s' x hs' l, hw s' x hs' l]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun i ↦ addShift s l a i + ((j i : ℕ) : ℂ) * a) =
      addShift (fun i ↦ s i + ((j i : ℕ) : ℂ) * a) l a from funext fun i ↦ by
    by_cases hi : i = l
    · subst hi; simp [add_right_comm]
    · simp [hi]]

/-- For any fixed `s`, `J(s; x)` is a monodromy eigensection with eigenvalue `1` on `D`. -/
theorem addMonodromy_periodicSection_on (hIR : IsIntegralRepOn a b D L φ ψ w g)
    {k : ℕ} (hb : b = (k : ℂ) * a) {s : Fin r → ℂ} {x : Fin n → ℂ} (hp : (s, x) ∈ D) (m : Fin n) :
    (addMonodromy a k L m x : V →ₗ[ℂ] V) (periodicSection a k w F s x) =
      periodicSection a k w F s x := by
  suffices ∀ t : ℕ, (addMonodromy a t L m x : V →ₗ[ℂ] V) (periodicSection a k w F s x) =
      periodicSection a k w F s (addShift x m ((t : ℂ) * a)) by
    rw [this k, ← hb, periodicSection_per_x_on hD hF hIR.w_per_x k hp m]
  intro t; induction t with
  | zero => simp
  | succ t ih =>
    rw [addMonodromy_succ, Units.val_mul, mul_apply_eq_comp, ih,
      ← periodicSection_shift_x_on hD hF hIR hb (mem_D_addShift_x_nat hD hp m t) m,
      addShift_addShift_same, show (t : ℂ) * a + a = ((t + 1 : ℕ) : ℂ) * a by push_cast; ring]
end MasterOn

section MasterGlobal
variable (hF : IsAddMasterFun a b φ ψ F)
include hF

/-- Global rank-`1` flat connection induced by a master function. -/
theorem IsAddMasterFun.isRankOneAddFlatConn {k : ℕ} (hb : b = (k : ℂ) * a) :
    IsRankOneAddFlatConn a b φ ψ := by
  rw [isRankOneAddFlatConn_def]
  exact IsAddMasterFunOn.isRankOneAddFlatConnOn (isJointAddShiftInvariant_univ a) hF hb
/-- Global unit `s`-monodromy induced by a master function. -/
theorem rankOneMonodromyS_eq_one_of_master {k : ℕ} (hb : b = (k : ℂ) * a) (l : Fin r)
    (s : Fin r → ℂ) (x : Fin n → ℂ) : rankOneMonodromyS a k φ l s x = 1 :=
  rankOneMonodromyS_eq_one_of_master_on (isJointAddShiftInvariant_univ a) hF hb l (Set.mem_univ _)
/-- Global unit `x`-monodromy induced by a master function. -/
theorem rankOneMonodromyX_eq_one_of_master {k : ℕ} (hb : b = (k : ℂ) * a) (m : Fin n)
    (s : Fin r → ℂ) (x : Fin n → ℂ) : rankOneMonodromyX a k ψ m s x = 1 :=
  rankOneMonodromyX_eq_one_of_master_on (isJointAddShiftInvariant_univ a) hF hb m (Set.mem_univ _)
/-- Globally, every point satisfies the Bethe ansatz equations when a master function exists. -/
theorem satisfiesAddBAE_of_master {k : ℕ} (hb : b = (k : ℂ) * a) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    SatisfiesAddBAE a k φ s x :=
  satisfiesAddBAE_of_master_on (isJointAddShiftInvariant_univ a) hF hb (Set.mem_univ _)
/-- Global parallel-transport ratio formula for a master function. -/
theorem parallelTransport_eq_div_of_master (ha : a ≠ 0) {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) :
    parallelTransport a φ ψ (s0, x0) (s1, x1) = F s1 x1 / F s0 x0 :=
  parallelTransport_eq_div_of_master_on (isJointAddShiftInvariant_univ a) hF ha (Set.mem_univ _) hp1
/-- Global relation `I(x^1) = F(s^0; x^0)^{-1} \cdot J(s^0; x^1)`. -/
theorem integralSection_eq_periodicSection_div (ha : a ≠ 0) (k : ℕ)
    (w : (Fin r → ℂ) → (Fin n → ℂ) → V) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ)
    {x1 : Fin n → ℂ} (hx1 : x1 ∈ addOrbit a x0) :
    integralSection a k φ ψ w s0 x0 x1 = (F s0 x0)⁻¹ • periodicSection a k w F s0 x1 :=
  integralSection_eq_periodicSection_div_on (isJointAddShiftInvariant_univ a) hF ha k w
    (Set.mem_univ _) hx1
/-- Global `b`-periodicity of `J(s; x)` in `x_m`. -/
theorem periodicSection_per_x (hw : ∀ s' x', ∀ m' : Fin n, w s' (addShift x' m' b) = w s' x')
    (k : ℕ) (s : Fin r → ℂ) (x : Fin n → ℂ) (m : Fin n) :
    periodicSection a k w F s (addShift x m b) = periodicSection a k w F s x :=
  periodicSection_per_x_on (isJointAddShiftInvariant_univ a) hF (fun s' x' _ m' ↦ hw s' x' m') k
    (Set.mem_univ _) m
/-- Global flatness relation `J(s; x_m + a) = L_m(x) J(s; x)`. -/
theorem periodicSection_shift_x (hIR : IsIntegralRep a b L φ ψ w g) {k : ℕ} (hb : b = (k : ℂ) * a)
    (s : Fin r → ℂ) (x : Fin n → ℂ) (m : Fin n) :
    periodicSection a k w F s (addShift x m a) =
      (L m x : V →ₗ[ℂ] V) (periodicSection a k w F s x) :=
  periodicSection_shift_x_on (isJointAddShiftInvariant_univ a) hF
    (by rwa [isIntegralRep_def] at hIR) hb (Set.mem_univ _) m
/-- Globally, for any fixed `s`, `J(s; ·)` is a flat section of `(L_m)`. -/
theorem periodicSection_flat (hIR : IsIntegralRep a b L φ ψ w g) {k : ℕ} (hb : b = (k : ℂ) * a)
    (s : Fin r → ℂ) : IsAddFlatSection a L (periodicSection a k w F s) :=
  (isAddFlatSection_iff a L _).mpr fun x m ↦ periodicSection_shift_x hF hIR hb s x m
/-- Global `a`-periodicity of `J(s; x)` in `s_l`. -/
theorem periodicSection_shift_s (hw : ∀ s' x', ∀ l' : Fin r, w (addShift s' l' b) x' = w s' x')
    {k : ℕ} (hb : b = (k : ℂ) * a) (s : Fin r → ℂ) (x : Fin n → ℂ) (l : Fin r) :
    periodicSection a k w F (addShift s l a) x = periodicSection a k w F s x :=
  periodicSection_shift_s_on (isJointAddShiftInvariant_univ a) hF (fun s' x' _ l' ↦ hw s' x' l')
    hb (Set.mem_univ _) l
/-- Global unit-eigenvalue monodromy eigensection corollary for `J(s; x)`. -/
theorem addMonodromy_periodicSection (hIR : IsIntegralRep a b L φ ψ w g) {k : ℕ}
    (hb : b = (k : ℂ) * a) (s : Fin r → ℂ) (x : Fin n → ℂ) (m : Fin n) :
    (addMonodromy a k L m x : V →ₗ[ℂ] V) (periodicSection a k w F s x) =
      periodicSection a k w F s x :=
  addMonodromy_periodicSection_on (isJointAddShiftInvariant_univ a) hF
    (by rwa [isIntegralRep_def] at hIR) hb (Set.mem_univ _) m
end MasterGlobal
end MasterFunProps
end PeriodicSolutions

section JointWitnesses
private abbrev WCLM := (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)
private abbrev WFun := (Fin 1 → ℂ) → (Fin 2 → ℂ) → ℂ
private abbrev WVec := (Fin 1 → ℂ) → (Fin 2 → ℂ) → Fin 2 → ℂ
private noncomputable def wDiag (d₀ d₁ : ℂ) : WCLM :=
  ContinuousLinearMap.pi ![d₀ • ContinuousLinearMap.proj 0, d₁ • ContinuousLinearMap.proj 1]
private lemma wDiag_apply (d₀ d₁ : ℂ) (v : Fin 2 → ℂ) (i : Fin 2) :
    wDiag d₀ d₁ v i = ![d₀, d₁] i * v i := by match i with | 0 | 1 => simp [wDiag]
private lemma wDiag_one : wDiag 1 1 = 1 := by ext v i; match i with | 0 | 1 => simp [wDiag_apply]
private lemma wDiag_mul (a₀ a₁ b₀ b₁ : ℂ) : wDiag a₀ a₁ * wDiag b₀ b₁ =
    wDiag (a₀ * b₀) (a₁ * b₁) := by
  ext v i; simp only [mul_apply_eq_comp, wDiag_apply]; match i with | 0 | 1 => simp; ring
private lemma wDiag_ne_scalar {d₀ d₁ : ℂ} (hne : d₀ ≠ d₁) (c : ℂ) : wDiag d₀ d₁ ≠ c • 1 := fun h ↦
  hne <| ((by simpa [wDiag_apply] using congrFun (DFunLike.congr_fun h ![1, 0]) 0 : d₀ = c).trans
    (by simpa [wDiag_apply] using congrFun (DFunLike.congr_fun h ![0, 1]) 1 : d₁ = c).symm)
private noncomputable def wUnit (d₀ d₁ : ℂ) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) : WCLMˣ := ⟨wDiag d₀ d₁,
  wDiag d₀⁻¹ d₁⁻¹, by rw [wDiag_mul, mul_inv_cancel₀ h₀, mul_inv_cancel₀ h₁, wDiag_one],
  by rw [wDiag_mul, inv_mul_cancel₀ h₀, inv_mul_cancel₀ h₁, wDiag_one]⟩
private lemma wDiag_flatOn {d₀ d₁ : Fin 2 → ℂ} (h₀ : ∀ m, d₀ m ≠ 0) (h₁ : ∀ m, d₁ m ≠ 0) :
    IsAddFlatConnOn 1 2 Set.univ (fun m _ ↦ clmUnitToGL (wUnit (d₀ m) (d₁ m) (h₀ m) (h₁ m))) :=
  (isAddFlatConnOn_iff 1 2 Set.univ _).mpr ⟨fun _ _ l m ↦ by
    rw [← map_mul, ← map_mul]; congr 1; ext1; simp [wUnit, wDiag_mul, mul_comm], fun _ _ _ _ ↦ rfl⟩
private lemma wOrb1 : (![1, 0] : Fin 2 → ℂ) ∈ addOrbit 1 ![0, 0] :=
  (mem_addOrbit_iff 1 ![0, 0] ![1, 0]).mpr ⟨![1, 0], by ext i; match i with | 0 | 1 => simp⟩
private noncomputable def wAlt (z : ℂ) : ℂ := Complex.exp (Complex.I * Real.pi * z)
private lemma wAlt_1 (z : ℂ) : wAlt (z + 1) = -wAlt z := by
  simp [wAlt, mul_add, Complex.exp_add, mul_comm Complex.I, Complex.exp_pi_mul_I]
private lemma wAlt_2 (z : ℂ) : wAlt (z + 2) = wAlt z := by
  rw [show z + 2 = z + 1 + 1 by ring, wAlt_1, wAlt_1, neg_neg]
private lemma wNe_neg {z : ℂ} (hz : z ≠ 0) (h : z = -z) : False := hz <|
  (mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h)).resolve_left two_ne_zero
private lemma wSum12 {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Fin 2) → α) :
    (∑ j : Fin 1 → Fin 2, f j) = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ (fun c ↦ f fun _ ↦ c)
    (fun j ↦ congrArg f (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)), Fin.sum_univ_two]
private lemma wExp_slope (c : ℂ) : Tendsto (fun ε : ℂ ↦ ε⁻¹ * (Complex.exp (ε * c) - 1))
    (𝓝[≠] 0) (𝓝 c) := (hasDerivAt_iff_tendsto_slope_zero.mp (by
  simpa using ((hasDerivAt_id (0 : ℂ)).mul_const c).cexp)).congr fun _ ↦ by simp [smul_eq_mul]
private lemma wDiag_slope (a₀ a₁ : ℂ) : Tendsto (fun ε : ℂ ↦ ε⁻¹ • (wDiag (Complex.exp (ε * a₀))
    (Complex.exp (ε * a₁)) - (1 : WCLM))) (𝓝[≠] 0) (𝓝 (wDiag a₀ a₁)) := by
  rw [show wDiag a₀ a₁ = a₀ • wDiag 1 0 + a₁ • wDiag 0 1 by
    ext _ i; match i with | 0 | 1 => simp [wDiag_apply]]
  exact (((wExp_slope a₀).smul_const _).add ((wExp_slope a₁).smul_const _)).congr fun _ ↦ by
    ext _ i; match i with | 0 | 1 => simp [wDiag_apply, smul_eq_mul]; ring
private lemma wExp_half (ε u : ℂ) : Complex.exp (ε * u) * Complex.exp (ε * (-u / 2)) =
    Complex.exp (ε * (u / 2)) := by rw [← Complex.exp_add]; congr 1; ring

/-- Unconditional non-degenerate (`n = 2, r = 1, k = 2`, `V = Fin 2 → ℂ`) joint witness for
Section 3.9 (`IsAddMasterFun`, `IsIntegralRep`, `periodicSection`, `addMonodromy`). -/
theorem exists_joint_witness_periodicSection :
    ∃ (a b : ℂ) (D : Set ((Fin 1 → ℂ) × (Fin 2 → ℂ)))
      (L : Fin 2 → (Fin 2 → ℂ) → LinearMap.GeneralLinearGroup ℂ (Fin 2 → ℂ))
      (φ : Fin 1 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → ℂ) (ψ : Fin 2 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → ℂ)
      (F : (Fin 1 → ℂ) → (Fin 2 → ℂ) → ℂ) (w : (Fin 1 → ℂ) → (Fin 2 → ℂ) → Fin 2 → ℂ)
      (g : Fin 1 → Fin 2 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → Fin 2 → ℂ) (s0 : Fin 1 → ℂ)
      (x0 x1 : Fin 2 → ℂ), a ≠ 0 ∧ b = (2 : ℕ) * a ∧ D = Set.univ ∧
      IsAddShiftInvariant a (Set.univ : Set (Fin 2 → ℂ)) ∧ IsJointAddShiftInvariant a D ∧
      IsAddFlatConnOn a b Set.univ L ∧ IsAddFlatConn a b L ∧ L 0 ≠ L 1 ∧ (∀ m (c : ℂ),
        (L m x0 : Module.End ℂ (Fin 2 → ℂ)) ≠ c • 1) ∧ IsAddMasterFunOn a b D φ ψ F ∧
      IsAddMasterFun a b φ ψ F ∧ (∀ s x, F s x ≠ 0) ∧ F s0 x0 ≠ F (addShift s0 0 a) x0 ∧
      F s0 x0 ≠ F s0 x1 ∧ φ 0 ≠ 1 ∧ ψ 0 ≠ ψ 1 ∧ IsRankOneAddFlatConnOn a b D φ ψ ∧
      IsRankOneAddFlatConn a b φ ψ ∧ IsIntegralRepOn a b D L φ ψ w g ∧ IsIntegralRep a b L φ ψ
        w g ∧ (∀ s x, w s x ≠ 0) ∧ (∀ l m s x, g l m s x ≠ 0) ∧ SatisfiesAddBAE a 2 φ s0 x0 ∧
      (s0, x0) ∈ D ∧ x1 ∈ addOrbit a x0 ∧ x1 ≠ x0 ∧ (∀ s x, periodicSection a 2 w F s x ≠ 0) ∧
      integralSection a 2 φ ψ w s0 x0 x0 ≠ 0 ∧ integralSection a 2 φ ψ w s0 x0 x1 ≠ 0 ∧
      IsAddFlatSectionOn a { x | (s0, x) ∈ D } L (periodicSection a 2 w F s0) ∧ IsAddFlatSection a L
        (periodicSection a 2 w F s0) ∧ (∀ m, periodicSection a 2 w F s0 (addShift x1 m a) =
        (L m x1 : Module.End ℂ (Fin 2 → ℂ)) (periodicSection a 2 w F s0 x1)) ∧ (∀ m,
        (addMonodromy a 2 L m x1 : Module.End ℂ (Fin 2 → ℂ)) (periodicSection a 2 w F s0 x1) =
        periodicSection a 2 w F s0 x1) := by
  let L : Fin 2 → (Fin 2 → ℂ) → LinearMap.GeneralLinearGroup ℂ (Fin 2 → ℂ) := fun m _ ↦
    clmUnitToGL (wUnit 1 (![2, 3] m) one_ne_zero (by match m with | 0 | 1 => norm_num))
  let F : WFun := fun s x ↦ wAlt (s 0 + x 0); let φ : Fin 1 → WFun := fun _ _ _ ↦ -1
  let ψ : Fin 2 → WFun := fun m _ _ ↦ ![-1, 1] m; let s0 : Fin 1 → ℂ := ![0]
  let w : WVec := fun s x ↦ (F s x)⁻¹ • ![1, wAlt (s 0)]; let x0 : Fin 2 → ℂ := ![0, 0]
  let g : Fin 1 → Fin 2 → WVec := fun _ m s x ↦ (F s x)⁻¹ • ![1, ![1 / 2, 1] m * wAlt (s 0)]
  let x1 : Fin 2 → ℂ := ![1, 0]; have hF_ne s x : F s x ≠ 0 := Complex.exp_ne_zero _
  have hFs1 s x : F (addShift s 0 1) x = -F s x := by
    simpa [F, add_right_comm] using wAlt_1 (s 0 + x 0)
  have hFs2 s x : F (addShift s 0 2) x = F s x := by
    simpa [F, add_right_comm] using wAlt_2 (s 0 + x 0)
  have hFx1 s x : ∀ m : Fin 2, F s (addShift x m 1) = ![-1, 1] m * F s x
    | 0 => by simpa [F, add_assoc] using wAlt_1 (s 0 + x 0) | 1 => by simp [F]
  have hFx2 s x : ∀ m : Fin 2, F s (addShift x m 2) = F s x
    | 0 => by simpa [F, add_assoc] using wAlt_2 (s 0 + x 0) | 1 => by simp [F]
  have hF : IsAddMasterFun 1 2 φ ψ F :=
    ⟨fun s x _ ↦ hF_ne s x, fun s x _ l ↦ by rw [Fin.eq_zero l]; exact hFs2 s x,
     fun s x _ m ↦ hFx2 s x m, fun s x _ l ↦ by rw [Fin.eq_zero l, hFs1]; simp [φ, hF_ne s x],
     fun s x _ m ↦ by rw [hFx1 s x m, mul_div_cancel_right₀ _ (hF_ne s x)]⟩
  have hIR_on : IsIntegralRepOn 1 2 Set.univ L φ ψ w g :=
    ⟨fun s x _ l ↦ by rw [Fin.eq_zero l]; simp [w, hFs2, wAlt_2], fun s x _ m ↦ by simp [w, hFx2],
     fun s x _ l i m ↦ by rw [Fin.eq_zero l, Fin.eq_zero i]; simp [g, hFs2, wAlt_2],
     fun s x _ l m j ↦ by rw [Fin.eq_zero l]; simp [g, hFx2], fun s x _ m ↦ by
       ext i; have hne := hF_ne s x; match m, i with
       | 0, 0 | 1, 0 => simp [ψ, w, φ, g, L, wUnit, wDiag_apply, hFx1, hFs1]
       | 0, 1 | 1, 1 =>
         simp [ψ, w, φ, g, L, wUnit, wDiag_apply, hFx1, hFs1, wAlt_1]; field_simp [hne]; ring⟩
  have hIR : IsIntegralRep 1 2 L φ ψ w g := by rw [isIntegralRep_def]; exact hIR_on
  have hper_ne s x : periodicSection 1 2 w F s x ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; rw [periodicSection_apply, wSum12] at h0; simp [w, hF_ne] at h0
  have hint_ne {y} (hy : y ∈ addOrbit 1 x0) : integralSection 1 2 φ ψ w s0 x0 y ≠ 0 := fun h ↦ by
    rw [integralSection_eq_periodicSection_div hF one_ne_zero 2 w s0 x0 hy] at h
    exact hper_ne s0 _ ((smul_eq_zero.mp h).resolve_left (inv_ne_zero (hF_ne s0 x0)))
  refine ⟨1, 2, Set.univ, L, φ, ψ, F, w, g, s0, x0, x1, one_ne_zero, by norm_num, rfl,
    isAddShiftInvariant_univ 1, isJointAddShiftInvariant_univ 1, wDiag_flatOn _ _,
    by rw [isAddFlatConn_def]; exact wDiag_flatOn _ _,
    fun h ↦ absurd (congrArg (fun f ↦ (f x0 : Module.End ℂ (Fin 2 → ℂ)) ![0, 1] 1) h)
      (by simp [L, wUnit, wDiag_apply]),
    fun m c h ↦ wDiag_ne_scalar (by match m with | 0 | 1 => norm_num) c <|
      ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun h v, hF, hF, hF_ne,
    fun h ↦ wNe_neg (hF_ne s0 x0) (h.trans (hFs1 s0 x0)),
    fun h ↦ wNe_neg (hF_ne s0 x0) (h.trans (by simpa [F, s0, x0, x1] using wAlt_1 0)),
    fun h ↦ absurd (congrFun (congrFun h s0) x0) (by simp [φ]; norm_num),
    fun h ↦ absurd (congrFun (congrFun h s0) x0) (by simp [ψ]; norm_num),
    hF.isRankOneAddFlatConnOn (isJointAddShiftInvariant_univ 1) (k := 2) (by norm_num),
    hF.isRankOneAddFlatConn (k := 2) (by norm_num), hIR_on, hIR,
    fun s x h ↦ by simp [w, hF_ne s x] at h, fun l m s x h ↦ by
      rw [Fin.eq_zero l] at h; simp [g, hF_ne s x] at h, satisfiesAddBAE_of_master hF
      (by norm_num) s0 x0, Set.mem_univ _, wOrb1, fun h ↦ absurd (congrFun h 0) (by simp [x1, x0]),
    hper_ne, hint_ne (mem_addOrbit_self 1 x0), hint_ne wOrb1,
    periodicSection_flat_on (isJointAddShiftInvariant_univ 1) hF hIR_on (by norm_num) s0,
    periodicSection_flat hF hIR (by norm_num) s0, fun m ↦ periodicSection_shift_x hF hIR
      (by norm_num) s0 x1 m, fun m ↦ addMonodromy_periodicSection hF hIR (by norm_num) s0 x1 m⟩

/-- Unconditional non-degenerate (`n = 2, r = 1, k = 2`, `V = Fin 2 → ℂ`) joint witness for
Section 3.8 (`SatisfiesCyclotomicBAE`, `cyclotomicHamiltonian_comm_on`, `_eigen_on`). -/
theorem exists_joint_witness_cyclotomicLimit :
    ∃ (a b : ℂ) (U : Set (Fin 2 → ℂ)) (D : Set ((Fin 1 → ℂ) × (Fin 2 → ℂ)))
      (L : ℂ → Fin 2 → (Fin 2 → ℂ) → ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))ˣ)
      (L₀ : Fin 2 → (Fin 2 → ℂ) → ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))ˣ)
      (X : Fin 2 → (Fin 2 → ℂ) → ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)))
      (φ : ℂ → Fin 1 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → ℂ) (φ₀ ξ : Fin 1 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → ℂ)
      (ψ : ℂ → Fin 2 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → ℂ) (ψ₀ ζ : Fin 2 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → ℂ)
      (w : ℂ → (Fin 1 → ℂ) → (Fin 2 → ℂ) → Fin 2 → ℂ) (w₀ : (Fin 1 → ℂ) → (Fin 2 → ℂ) → Fin 2 → ℂ)
      (g : ℂ → Fin 1 → Fin 2 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → Fin 2 → ℂ)
      (g₀ : Fin 1 → Fin 2 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → Fin 2 → ℂ)
      (s0 : Fin 1 → ℂ) (x0 x1 : Fin 2 → ℂ), a ≠ 0 ∧ b = (2 : ℕ) * a ∧ U = Set.univ ∧ D = Set.univ ∧
      IsAddShiftInvariant a U ∧ IsJointAddShiftInvariant a D ∧ (s0, x0) ∈ D ∧ x1 ∈ addOrbit a x0 ∧
      x1 ≠ x0 ∧ (∀ᶠ ε in 𝓝[≠] 0, IsAddFlatConnOn a b U (fun i y ↦ clmUnitToGL (L ε i y))) ∧
      (∀ᶠ ε in 𝓝[≠] 0, IsAddFlatConn a b (fun i y ↦ clmUnitToGL (L ε i y))) ∧ (∀ᶠ ε in 𝓝[≠] 0,
        IsRankOneAddFlatConnOn a b D (φ ε) (ψ ε)) ∧ (∀ᶠ ε in 𝓝[≠] 0, IsRankOneAddFlatConn a b
        (φ ε) (ψ ε)) ∧ (∀ᶠ ε in 𝓝[≠] 0, IsIntegralRepOn a b D (fun i y ↦ clmUnitToGL (L ε i y))
        (φ ε) (ψ ε) (w ε) (g ε)) ∧ (∀ᶠ ε in 𝓝[≠] 0, IsIntegralRep a b (fun i y ↦ clmUnitToGL
        (L ε i y)) (φ ε) (ψ ε) (w ε) (g ε)) ∧ (∀ s x, (s, x) ∈ D → ∀ l, φ₀ l s x ≠ 0) ∧
      (∀ s x, (s, x) ∈ D → ∀ i, ψ₀ i s x ≠ 0) ∧ (∀ s x, (s, x) ∈ D → ∀ l, rankOneMonodromyS
        a 2 φ₀ l s x = 1) ∧ (∀ s x, (s, x) ∈ D → ∀ i, rankOneMonodromyX a 2 ψ₀ i s x = 1) ∧
      (∀ y ∈ U, ∀ m, clmAddMonodromy a 2 L₀ m y = 1) ∧ (∀ y ∈ U, ∀ i, Tendsto (fun ε ↦ ε⁻¹ •
        ((L ε i y : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) - ↑(L₀ i y))) (𝓝[≠] 0) (𝓝 (↑(L₀ i y) *
        X i y))) ∧ (∀ s x, (s, x) ∈ D → ∀ l, Tendsto (fun ε ↦ ε⁻¹ * (φ ε l s x - φ₀ l s x))
        (𝓝[≠] 0) (𝓝 (φ₀ l s x * ξ l s x))) ∧ (∀ s x, (s, x) ∈ D → ∀ i, Tendsto (fun ε ↦
        ε⁻¹ * (ψ ε i s x - ψ₀ i s x)) (𝓝[≠] 0) (𝓝 (ψ₀ i s x * ζ i s x))) ∧ (∀ s x, (s, x) ∈ D →
        Tendsto (fun ε ↦ w ε s x) (𝓝[≠] 0) (𝓝 (w₀ s x))) ∧ (∀ s x, (s, x) ∈ D → ∀ l i,
        Tendsto (fun ε ↦ g ε l i s x) (𝓝[≠] 0) (𝓝 (g₀ l i s x))) ∧ X 0 ≠ X 1 ∧
      (∀ m (c : ℂ), X m x0 ≠ c • 1) ∧ ξ 0 ≠ 0 ∧ ζ 0 ≠ ζ 1 ∧ rankOneLogMonodromyX a 2 ζ 0 s0 x0 ≠
        rankOneLogMonodromyX a 2 ζ 1 s0 x0 ∧ (∀ s x, w₀ s x ≠ 0) ∧ (∀ l m s x, g₀ l m s x ≠ 0) ∧
      SatisfiesCyclotomicBAE a 2 ξ s0 x0 ∧ integralSection a 2 φ₀ ψ₀ w₀ s0 x0 x0 ≠ 0 ∧
      integralSection a 2 φ₀ ψ₀ w₀ s0 x0 x1 ≠ 0 ∧ cyclotomicHamiltonian a 2 L₀ X 0 x0 *
        cyclotomicHamiltonian a 2 L₀ X 1 x0 = cyclotomicHamiltonian a 2 L₀ X 1 x0 *
        cyclotomicHamiltonian a 2 L₀ X 0 x0 ∧ cyclotomicHamiltonian a 2 L₀ X 0 x0 ≠
        cyclotomicHamiltonian a 2 L₀ X 1 x0 ∧ (∀ m (c : ℂ), cyclotomicHamiltonian a 2 L₀ X m
        x0 ≠ c • 1) ∧ IsAddFlatSectionOn a (addOrbit a x0) (fun m y ↦ clmUnitToGL (L₀ m y))
        (integralSection a 2 φ₀ ψ₀ w₀ s0 x0) ∧ (∀ m, cyclotomicHamiltonian a 2 L₀ X m x1
        (integralSection a 2 φ₀ ψ₀ w₀ s0 x0 x1) = rankOneLogMonodromyX a 2 ζ m s0 x0 •
        integralSection a 2 φ₀ ψ₀ w₀ s0 x0 x1) ∧ (∀ m, cyclotomicHamiltonian a 2 L₀ X m x0
        (integralSection a 2 φ₀ ψ₀ w₀ s0 x0 x0) = rankOneLogMonodromyX a 2 ζ m s0 x0 •
        integralSection a 2 φ₀ ψ₀ w₀ s0 x0 x0) := by
  let L : ℂ → Fin 2 → (Fin 2 → ℂ) → WCLMˣ := fun ε m _ ↦ wUnit (Complex.exp (ε * ![2, 5] m))
    (Complex.exp (ε * ![3, 7] m)) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  let L₀ : Fin 2 → (Fin 2 → ℂ) → WCLMˣ := fun _ _ ↦ 1; let w₀ : WVec := fun _ _ ↦ ![1, 0]
  let X : Fin 2 → (Fin 2 → ℂ) → WCLM := fun m _ ↦ wDiag (![2, 5] m) (![3, 7] m)
  let φ : ℂ → Fin 1 → WFun := fun ε _ s _ ↦ Complex.exp (ε * wAlt (s 0))
  let φ₀ : Fin 1 → WFun := fun _ _ _ ↦ 1; let ξ : Fin 1 → WFun := fun _ s _ ↦ wAlt (s 0)
  let ψ : ℂ → Fin 2 → WFun := fun ε m _ _ ↦ Complex.exp (ε * ![2, 5] m)
  let ψ₀ : Fin 2 → WFun := fun _ _ _ ↦ 1; let ζ : Fin 2 → WFun := fun m _ _ ↦ ![2, 5] m
  let w : ℂ → WVec := fun _ ↦ w₀; let s0 : Fin 1 → ℂ := ![0]; let x1 : Fin 2 → ℂ := ![1, 0]
  let g : ℂ → Fin 1 → Fin 2 → WVec := fun ε _ _ s _ _ ↦ Complex.exp (ε * (wAlt (s 0) / 2))
  let g₀ : Fin 1 → Fin 2 → WVec := fun _ _ _ _ _ ↦ 1; let x0 : Fin 2 → ℂ := ![0, 0]
  have hconn_on (ε : ℂ) : IsRankOneAddFlatConnOn 1 2 Set.univ (φ ε) (ψ ε) :=
    ⟨fun _ _ _ _ ↦ Complex.exp_ne_zero _, fun _ _ _ _ ↦ Complex.exp_ne_zero _, fun s _ _ l i ↦ by
      rw [Fin.eq_zero l, Fin.eq_zero i]; simp [φ, wAlt_2], fun _ _ _ _ _ ↦ rfl,
     fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ l i ↦ Subsingleton.elim l i ▸ rfl,
     fun _ _ _ _ _ ↦ by simp [ψ, mul_comm], fun _ _ _ _ _ ↦ by simp [φ, ψ, mul_comm]⟩
  have hIR_on (ε : ℂ) : IsIntegralRepOn 1 2 Set.univ (fun i y ↦ clmUnitToGL (L ε i y))
      (φ ε) (ψ ε) (w ε) (g ε) :=
    ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun s _ _ l i m ↦ by
      rw [Fin.eq_zero l, Fin.eq_zero i]; simp [g, wAlt_2], fun _ _ _ _ _ _ ↦ rfl,
     fun s x _ m ↦ by ext i; match i with
      | 0 | 1 => simp [ψ, w, w₀, φ, g, L, wUnit, wDiag_apply, wAlt_1, wExp_half]⟩
  have hconn_ev : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), IsRankOneAddFlatConn 1 2 (φ ε) (ψ ε) :=
    Eventually.of_forall fun ε ↦ by rw [isRankOneAddFlatConn_def]; exact hconn_on ε
  have hIR_ev : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), IsIntegralRep 1 2 (fun i y ↦ clmUnitToGL (L ε i y))
      (φ ε) (ψ ε) (w ε) (g ε) :=
    Eventually.of_forall fun ε ↦ by rw [isIntegralRep_def]; exact hIR_on ε
  have hL_lim y i : Tendsto (fun ε ↦ ε⁻¹ • ((L ε i y : WCLM) - (L₀ i y : WCLM))) (𝓝[≠] 0)
      (𝓝 ((L₀ i y : WCLM) * X i y)) := by simpa [L, L₀, X, wUnit] using wDiag_slope _ _
  have hφ_lim s x (l : Fin 1) : Tendsto (fun ε ↦ ε⁻¹ * (φ ε l s x - φ₀ l s x)) (𝓝[≠] 0)
      (𝓝 (φ₀ l s x * ξ l s x)) := by rw [Fin.eq_zero l]; simpa [φ, φ₀, ξ] using wExp_slope _
  have hψ_lim s x i : Tendsto (fun ε ↦ ε⁻¹ * (ψ ε i s x - ψ₀ i s x)) (𝓝[≠] 0)
      (𝓝 (ψ₀ i s x * ζ i s x)) := by simpa [ψ, ψ₀, ζ] using wExp_slope (![2, 5] i)
  have hw_lim s x : Tendsto (fun ε ↦ w ε s x) (𝓝[≠] 0) (𝓝 (w₀ s x)) := tendsto_const_nhds
  have hg_lim s x (l : Fin 1) i : Tendsto (fun ε ↦ g ε l i s x) (𝓝[≠] 0) (𝓝 (g₀ l i s x)) :=
    tendsto_pi_nhds.mpr fun _ ↦ by simpa [g, g₀] using tendsto_of_tendsto_inv_mul_sub (wExp_slope _)
  have hL₀_mon y m : clmAddMonodromy 1 2 L₀ m y = 1 := by simp [clmAddMonodromy, L₀]
  have hφ₀_mon s x l : rankOneMonodromyS 1 2 φ₀ l s x = 1 := by simp [rankOneMonodromyS_apply, φ₀]
  have hψ₀_mon s x i : rankOneMonodromyX 1 2 ψ₀ i s x = 1 := by simp [rankOneMonodromyX_apply, ψ₀]
  have hbae : SatisfiesCyclotomicBAE 1 2 ξ s0 x0 := fun l ↦ by
    rw [Fin.eq_zero l, rankOneLogMonodromyS_apply, Fin.sum_univ_two]; simp [ξ, wAlt_1]
  have hint_ne {y} (hy : y ∈ addOrbit 1 x0) : integralSection 1 2 φ₀ ψ₀ w₀ s0 x0 y ≠ 0 := fun h ↦ by
    rw [integralSection_eq_periodicSection_div (⟨fun _ _ _ ↦ one_ne_zero, fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ by simp [φ₀], fun _ _ _ _ ↦ by simp [ψ₀]⟩ :
      IsAddMasterFun 1 2 φ₀ ψ₀ (fun _ _ ↦ (1 : ℂ))) one_ne_zero 2 w₀ s0 x0 hy, inv_one,
      one_smul, periodicSection_apply, wSum12] at h; have h0 := congrFun h 0; simp [w₀] at h0
  have hham m y : cyclotomicHamiltonian 1 2 L₀ X m y = (2 : ℂ) • X m y := by
    simp [cyclotomicHamiltonian, clmAddMonodromy, L₀, X, two_smul]
  have heigen {y} (hy : y ∈ addOrbit 1 x0) (m : Fin 2) := cyclotomicHamiltonian_eigen hconn_ev
    hIR_ev one_ne_zero (by norm_num) s0 x0 (fun _ _ _ ↦ one_ne_zero) (fun _ _ _ ↦ one_ne_zero)
    (hφ₀_mon s0 x0) hw_lim hg_lim m hL_lim hφ_lim hψ_lim (hψ₀_mon s0 x0 m) hy (hL₀_mon y m) hbae
  refine ⟨1, 2, Set.univ, Set.univ, L, L₀, X, φ, φ₀, ξ, ψ, ψ₀, ζ, w, w₀, g, g₀, s0, x0, x1,
    one_ne_zero, by norm_num, rfl, rfl, isAddShiftInvariant_univ 1, isJointAddShiftInvariant_univ 1,
    Set.mem_univ _, wOrb1, fun h ↦ absurd (congrFun h 0) (by simp [x1, x0]),
    Eventually.of_forall (fun _ ↦ wDiag_flatOn _ _),
    Eventually.of_forall (fun _ ↦ by rw [isAddFlatConn_def]; exact wDiag_flatOn _ _),
    Eventually.of_forall hconn_on, hconn_ev, Eventually.of_forall hIR_on, hIR_ev,
    fun _ _ _ _ ↦ one_ne_zero, fun _ _ _ _ ↦ one_ne_zero, fun s x _ ↦ hφ₀_mon s x,
    fun s x _ ↦ hψ₀_mon s x, fun y _ ↦ hL₀_mon y, fun y _ ↦ hL_lim y, fun s x _ ↦ hφ_lim s x,
    fun s x _ ↦ hψ_lim s x, fun s x _ ↦ hw_lim s x, fun s x _ ↦ hg_lim s x,
    fun h ↦ absurd (congrFun (congrArg (fun f ↦ f x0 ![1, 0]) h) 0) (by simp [X, wDiag_apply]),
    fun m c ↦ by match m with | 0 | 1 => exact wDiag_ne_scalar (by norm_num) c,
    fun h ↦ absurd (congrFun (congrFun h s0) x0) (by simp [ξ, wAlt]), fun h ↦ absurd
      (congrFun (congrFun h s0) x0) (by simp [ζ]), fun h ↦ by simp [rankOneLogMonodromyX, ζ] at h,
    fun s x h ↦ by simp [w₀] at h, fun _ _ s x h ↦ absurd (congrFun h 0) (by simp [g₀]),
    hbae, hint_ne (mem_addOrbit_self 1 x0), hint_ne wOrb1, cyclotomicHamiltonian_comm
      (Eventually.of_forall fun _ ↦ by rw [isAddFlatConn_def]; exact wDiag_flatOn _ _) (by norm_num)
      x0 0 1 hL_lim (hL₀_mon x0 0) (hL₀_mon x0 1), fun h ↦ absurd (congrFun (DFunLike.congr_fun
        (show X 0 x0 = X 1 x0 by simpa [hham] using h) ![1, 0]) 0) (by simp [X, wDiag_apply]),
    fun m c h ↦ by
      rw [hham m x0, ← eq_inv_smul_iff₀ (by norm_num : (2 : ℂ) ≠ 0), smul_smul] at h
      exact wDiag_ne_scalar (by match m with | 0 | 1 => norm_num) (2⁻¹ * c) h,
    cyclotomicIntegralSection_flat hconn_ev hIR_ev one_ne_zero (by norm_num) s0 x0
      (fun _ _ _ ↦ one_ne_zero) (fun _ _ _ ↦ one_ne_zero) (hφ₀_mon s0 x0) hw_lim hg_lim
      (fun y m ↦ tendsto_of_tendsto_inv_smul_sub (hL_lim y m)) (fun s x l ↦
        tendsto_of_tendsto_inv_mul_sub (hφ_lim s x l)) (fun s x m ↦
          tendsto_of_tendsto_inv_mul_sub (hψ_lim s x m)), heigen wOrb1,
            heigen (mem_addOrbit_self 1 x0)⟩
end JointWitnesses
end
end Papers.arxiv_2609_17742
