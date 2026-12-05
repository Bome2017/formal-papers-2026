module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel P. Byott, Edgar Jasko, "Magma
   Automorphisms and Quasi-Linear Cycle Sets", arXiv:2609.20028,
   https://arxiv.org/abs/2609.20028. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20028.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Abel

/-!
# Basic Properties of Magma Automorphisms and Socles

Formalization of Sections 2.4–2.7 of Nigel P. Byott and Edgar Jasko, *Magma Automorphisms and
Quasi-Linear Cycle Sets* (`arXiv:2609.20028`), using standard Lean axioms only.

## Main declarations

- `commute_of_mem_autMag`, `commute_tauTilde_of_mem_autMag`: Proposition 2.5 (elements of
  $\mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ commute with both $\tau$ and $\tilde{\tau}$).
- `autMag_of_mem_addAut`, `autMag_eq_centralizer_of_mem_addAut`: Proposition 2.6
  ($\mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ equals the centralizer of $\tau$ in $\mathrm{Sym}_0(A)$
  when $\tau \in \mathrm{Aut}_{\mathrm{gp}}(A)$).
- `mem_autMag_comm`: Proposition 2.7 (reciprocity $\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)
  \iff \tau \in \mathrm{Aut}_{\mathrm{mag}}(A, \sigma)$).
- `addAutConjEquiv`, `socle_conj_addAut`, `mem_autMag_conj_addAut_iff`,
  `isCounterexample_conj_addAut`: Proposition 2.8 and Corollary 2.9 (conjugation by
  $\mathrm{Aut}_{\mathrm{gp}}(A)$).
- `example210Tau`, `mem_socle_example210Tau_iff`, `example210Tau_socle_not_closed`,
  `example210Tau_image_socle_ne`: Example 2.10 on $C_3 \times C_3$.
- `mem_socle_inv_iff`, `socle_inv_eq_image`, `prop_inv_tau_literal_counterexample`: sharp repair
  and counterexample for the literal statement of Proposition 2.11.
- `image_socle_eq_self_of_isAddCyclic`, `socle_le_socle_pow`, `socle_pow_eq_of_coprime`,
  `isCounterexample_pow_of_coprime`: Proposition 2.12 and Corollary 2.13 (cyclic groups and
  coprime powers).
- `conjectureHoldsForPair_prime_iff`, `conjectureHoldsForPair_prime_iff_eq`: Proposition 2.14
  (restatement of Conjecture 1.2 when $|A|$ is prime).
-/

public section

namespace Papers.arxiv_2609_20028

section BasicProps

variable {A : Type*} [AddCommGroup A]

/-! ### Section 2.4: Some properties of $\mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ -/

/-- Every magma automorphism of $(A, \tau)$ commutes with $\tau$ (Proposition 2.5, first part). -/
theorem commute_of_mem_autMag {τ σ : symo A} (hσ : σ ∈ autMag τ) : Commute σ τ := by
  change σ * τ = τ * σ
  ext b
  have h := (mem_autMag_iff.mp hσ) 0 b
  simpa only [symo_mul_apply, tauMul_zero_left, symo_apply_zero] using h

/-- Permutation-level form of `commute_of_mem_autMag`. -/
theorem commute_perm_of_mem_autMag {τ σ : symo A} (hσ : σ ∈ autMag τ) : Commute σ.1 τ.1 :=
  congrArg Subtype.val (commute_of_mem_autMag hσ)

/-- Every magma automorphism of $(A, \tau)$ commutes with $\tilde{\tau}$ (Proposition 2.5,
second part). -/
theorem commute_tauTilde_of_mem_autMag {τ σ : symo A} (hσ : σ ∈ autMag τ) :
    Commute σ (tauTilde τ) := by
  change σ * tauTilde τ = tauTilde τ * σ
  ext a
  have h := (mem_autMag_iff.mp hσ) a a
  simpa only [symo_mul_apply, tauMul_self] using h

/-- Permutation-level form of `commute_tauTilde_of_mem_autMag`. -/
theorem commute_tauTilde_perm_of_mem_autMag {τ σ : symo A} (hσ : σ ∈ autMag τ) :
    Commute σ.1 (tauTilde τ).1 :=
  congrArg Subtype.val (commute_tauTilde_of_mem_autMag hσ)

/-- If $\tau \in \mathrm{Aut}_{\mathrm{gp}}(A)$, then $\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A,
\tau)$ if and only if $\sigma$ commutes with $\tau$ (Proposition 2.6). -/
theorem autMag_of_mem_addAut {τ : symo A} (hτ : τ ∈ addAutSubgroup A) (σ : symo A) :
    σ ∈ autMag τ ↔ Commute σ τ := by
  constructor
  · exact commute_of_mem_autMag
  · intro hcomm
    rw [mem_autMag_iff]
    intro a b
    have hmul : ∀ x y : A, tauMul τ x y = τ.1 y := fun x y ↦ by
      rw [tauMul_apply, addAutSubgroup_map_sub hτ, addAutSubgroup_map_neg hτ]
      abel
    rw [hmul, hmul]
    exact DFunLike.congr_fun (congrArg Subtype.val hcomm) b

/-- Subgroup-equality form of Proposition 2.6: if $\tau \in \mathrm{Aut}_{\mathrm{gp}}(A)$, then
$\mathrm{Aut}_{\mathrm{mag}}(A, \tau) = C_{\mathrm{Sym}_0(A)}(\tau)$. -/
theorem autMag_eq_centralizer_of_mem_addAut {τ : symo A} (hτ : τ ∈ addAutSubgroup A) :
    autMag τ = Subgroup.centralizer {τ} := by
  ext σ
  rw [autMag_of_mem_addAut hτ, Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

private theorem mem_autMag_symm {τ σ : symo A} (hσ : σ ∈ autMag τ) : τ ∈ autMag σ := by
  rw [mem_autMag_iff]
  intro c d
  have h1 := (mem_autMag_iff.mp hσ) (-c) (d - c)
  simp only [tauMul_apply] at h1 ⊢
  have hsub1 : d - c - -c = d := by abel
  have hsub2 : - -c = c := neg_neg c
  rw [hsub1, hsub2] at h1
  have htilde : σ.1 (-τ.1 c) = -τ.1 (-σ.1 (-c)) := by
    have ht := DFunLike.congr_fun (commute_tauTilde_perm_of_mem_autMag hσ) (-c)
    simpa only [Equiv.Perm.mul_apply, tauTilde_apply, neg_neg] using ht
  have hneg : τ.1 (-σ.1 (-c)) = -σ.1 (-τ.1 c) := by
    rw [htilde, neg_neg]
  rw [hneg, sub_neg_eq_add] at h1
  exact eq_sub_of_add_eq h1.symm

/-- Reciprocity of magma automorphisms: for all $\tau, \sigma \in \mathrm{Sym}_0(A)$,
$\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ if and only if
$\tau \in \mathrm{Aut}_{\mathrm{mag}}(A, \sigma)$ (Proposition 2.7). -/
theorem mem_autMag_comm (τ σ : symo A) : σ ∈ autMag τ ↔ τ ∈ autMag σ :=
  ⟨mem_autMag_symm, mem_autMag_symm⟩

/-! ### Section 2.5: Conjugation by a group automorphism -/

/-- Conjugating $\tau$ by $\alpha \in \mathrm{Aut}_{\mathrm{gp}}(A)$ induces a pointed magma
isomorphism $\alpha : (A, \tau) \to (A, \alpha \tau \alpha^{-1})$ (Proposition 2.8). -/
def addAutConjEquiv (τ : symo A) (α : addAutSubgroup A) :
    PointedMagmaEquiv (tauMagma τ) (tauMagma (α.1 * τ * α.1⁻¹)) where
  toEquiv := α.1.1
  map_mul' a b := by
    simp only [tauMagma_mul]
    change α.1.1 (tauMul τ a b) = tauMul (α.1 * τ * α.1⁻¹) (α.1.1 a) (α.1.1 b)
    simp only [tauMul_apply, symo_mul_apply, symo_inv_apply]
    have hinv : α.1⁻¹ ∈ addAutSubgroup A := (addAutSubgroup A).inv_mem α.2
    rw [addAutSubgroup_map_sub α.2]
    have hsub := addAutSubgroup_map_sub hinv (α.1.1 b) (α.1.1 a)
    have hneg := addAutSubgroup_map_neg hinv (α.1.1 a)
    simp only [symo_inv_apply, Equiv.symm_apply_apply] at hsub hneg
    rw [hsub, hneg]
  map_zero' := by
    simp only [tauMagma_zero]
    exact symo_apply_zero α.1

@[simp]
theorem addAutConjEquiv_apply (τ : symo A) (α : addAutSubgroup A) (a : A) :
    addAutConjEquiv τ α a = α.1.1 a := by rfl

/-- Conjugating $\tau$ by $\alpha \in \mathrm{Aut}_{\mathrm{gp}}(A)$ maps the socle to
$\alpha(\mathrm{Soc}(A, \tau))$ (consequence of Proposition 2.8). -/
theorem socle_conj_addAut (τ : symo A) (α : addAutSubgroup A) :
    (socle (α.1 * τ * α.1⁻¹) : Set A) = α.1.1 '' (socle τ : Set A) := by
  have hα : ∀ x y : A, α.1.1 (x + y) = α.1.1 x + α.1.1 y := mem_addAutSubgroup_iff.mp α.2
  have hinv : ∀ x y : A, α.1.1.symm (x + y) = α.1.1.symm x + α.1.1.symm y :=
    mem_addAutSubgroup_iff.mp ((addAutSubgroup A).inv_mem α.2)
  ext x
  simp only [SetLike.mem_coe, mem_socle_iff, Set.mem_image]
  constructor
  · intro hx
    refine ⟨α.1.1.symm x, fun b ↦ ?_, Equiv.apply_symm_apply α.1.1 x⟩
    have h := hx (α.1.1 b)
    simp only [symo_mul_apply, symo_inv_apply, hinv, Equiv.symm_apply_apply] at h
    rw [← hα] at h
    exact α.1.1.injective h
  · rintro ⟨a, ha, rfl⟩ b
    simp only [symo_mul_apply, symo_inv_apply, hinv, Equiv.symm_apply_apply, ha, hα]

/-- Conjugation by $\alpha \in \mathrm{Aut}_{\mathrm{gp}}(A)$ preserves triviality of the socle. -/
theorem socle_conj_addAut_eq_bot_iff (τ : symo A) (α : addAutSubgroup A) :
    socle (α.1 * τ * α.1⁻¹) = ⊥ ↔ socle τ = ⊥ := by
  rw [← SetLike.coe_set_eq, socle_conj_addAut, AddSubgroup.coe_bot,
    ← SetLike.coe_set_eq (p := socle τ), AddSubgroup.coe_bot]
  constructor
  · intro h
    ext a
    simp only [SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro ha
      have hmem : α.1.1 a ∈ ({0} : Set A) := h ▸ Set.mem_image_of_mem α.1.1 ha
      rw [Set.mem_singleton_iff, ← symo_apply_zero α.1] at hmem
      exact α.1.1.injective hmem
    · rintro rfl
      exact (socle τ).zero_mem
  · intro h
    rw [h, Set.image_singleton, symo_apply_zero]

/-- Conjugation by $\alpha \in \mathrm{Aut}_{\mathrm{gp}}(A)$ conjugates
$\mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ to
$\mathrm{Aut}_{\mathrm{mag}}(A, \alpha \tau \alpha^{-1})$ (consequence of Proposition 2.8). -/
theorem mem_autMag_conj_addAut_iff (τ σ : symo A) (α : addAutSubgroup A) :
    α.1 * σ * α.1⁻¹ ∈ autMag (α.1 * τ * α.1⁻¹) ↔ σ ∈ autMag τ := by
  have heq := (addAutConjEquiv τ α).map_mul
  simp only [addAutConjEquiv_apply, tauMagma_mul] at heq
  rw [mem_autMag_iff, mem_autMag_iff]
  constructor
  · intro h a b
    have h1 := h (α.1.1 a) (α.1.1 b)
    simp only [symo_mul_apply, symo_inv_apply, Equiv.symm_apply_apply] at h1
    rw [← heq a b, Equiv.symm_apply_apply, ← heq (σ.1 a) (σ.1 b)] at h1
    exact α.1.1.injective h1
  · intro h u v
    have h1 := h (α.1.1.symm u) (α.1.1.symm v)
    simp only [symo_mul_apply, symo_inv_apply]
    have h2 : tauMul (α.1 * τ * α.1⁻¹) u v = α.1.1 (tauMul τ (α.1.1.symm u) (α.1.1.symm v)) := by
      simpa only [Equiv.apply_symm_apply] using (heq (α.1.1.symm u) (α.1.1.symm v)).symm
    rw [h2, Equiv.symm_apply_apply, h1, heq]

/-- Conjugating a counterexample by $\alpha \in \mathrm{Aut}_{\mathrm{gp}}(A)$ yields a
counterexample (Corollary 2.9). -/
theorem isCounterexample_conj_addAut {τ : symo A} (hτ : IsCounterexample τ)
    (α : addAutSubgroup A) : IsCounterexample (α.1 * τ * α.1⁻¹) := by
  rw [isCounterexample_iff] at hτ ⊢
  rcases hτ with ⟨hsocτ, σ, hσ, hsocσ⟩
  refine ⟨(socle_conj_addAut_eq_bot_iff τ α).mpr hsocτ, α.1 * σ * α.1⁻¹, ?_, ?_⟩
  · exact (mem_autMag_conj_addAut_iff τ σ α).mpr hσ
  · exact (socle_conj_addAut_eq_bot_iff σ α).mpr hsocσ

/-- Equivalence form of Corollary 2.9: $\alpha \tau \alpha^{-1}$ is a counterexample if and only if
$\tau$ is. -/
theorem isCounterexample_conj_addAut_iff (τ : symo A) (α : addAutSubgroup A) :
    IsCounterexample (α.1 * τ * α.1⁻¹) ↔ IsCounterexample τ := by
  constructor
  · intro h
    have h' := isCounterexample_conj_addAut h α⁻¹
    have heq : α⁻¹.1 * (α.1 * τ * α.1⁻¹) * α⁻¹.1⁻¹ = τ := by
      change α.1⁻¹ * (α.1 * τ * α.1⁻¹) * α.1⁻¹⁻¹ = τ
      simp [mul_assoc]
    rwa [heq] at h'
  · intro h
    exact isCounterexample_conj_addAut h α

/-! ### Section 2.6: Some properties of the socle (Example 2.10, Propositions 2.11–2.12,
Corollary 2.13) -/

/-- Underlying function for $\tau = (01, 10)(02, 20, 12, 21, 22)$ on
$C_3 \times C_3 = \mathrm{ZMod}\,3 \times \mathrm{ZMod}\,3$ (Example 2.10). -/
private def example210Fun : ZMod 3 × ZMod 3 → ZMod 3 × ZMod 3
  | (0, 0) => (0, 0)
  | (0, 1) => (1, 0)
  | (1, 0) => (0, 1)
  | (1, 1) => (1, 1)
  | (0, 2) => (2, 0)
  | (2, 0) => (1, 2)
  | (1, 2) => (2, 1)
  | (2, 1) => (2, 2)
  | (2, 2) => (0, 2)

private def example210Inv : ZMod 3 × ZMod 3 → ZMod 3 × ZMod 3
  | (0, 0) => (0, 0)
  | (1, 0) => (0, 1)
  | (0, 1) => (1, 0)
  | (1, 1) => (1, 1)
  | (2, 0) => (0, 2)
  | (1, 2) => (2, 0)
  | (2, 1) => (1, 2)
  | (2, 2) => (2, 1)
  | (0, 2) => (2, 2)

/-- The permutation $\tau = (01, 10)(02, 20, 12, 21, 22) \in \mathrm{Sym}_0(C_3 \times C_3)$
from Example 2.10. -/
def example210Tau : symo (ZMod 3 × ZMod 3) :=
  ⟨{ toFun := example210Fun
     invFun := example210Inv
     left_inv := by decide
     right_inv := by decide }, mem_symo_iff.mpr rfl⟩

/-- In Example 2.10, $\mathrm{Soc}(C_3 \times C_3, \tau) = \{(0, 0), (0, 1), (0, 2)\}$. -/
theorem mem_socle_example210Tau_iff (a : ZMod 3 × ZMod 3) :
    a ∈ socle example210Tau ↔ a.1 = 0 := by
  rw [mem_socle_iff]
  revert a
  decide

/-- In Example 2.10, $(0, 1) \cdot_\tau (0, 1) = (1, 0) \notin \mathrm{Soc}(C_3 \times C_3, \tau)$,
so the socle is not a submagma. -/
theorem example210Tau_socle_not_closed :
    tauMul example210Tau (0, 1) (0, 1) ∉ socle example210Tau := by
  rw [mem_socle_example210Tau_iff, tauMul_apply]
  decide

/-- In Example 2.10, $\tau(\mathrm{Soc}(C_3 \times C_3, \tau)) \neq
\mathrm{Soc}(C_3 \times C_3, \tau)$. -/
theorem example210Tau_image_socle_ne :
    example210Tau.1 '' (socle example210Tau : Set (ZMod 3 × ZMod 3)) ≠
      (socle example210Tau : Set (ZMod 3 × ZMod 3)) := by
  intro h
  have hmem : (1, 0) ∈ example210Tau.1 '' (socle example210Tau : Set (ZMod 3 × ZMod 3)) :=
    ⟨(0, 1), (mem_socle_example210Tau_iff (0, 1)).mpr rfl, rfl⟩
  rw [h, SetLike.mem_coe, mem_socle_example210Tau_iff] at hmem
  exact absurd hmem (by decide)

/-- Sharp repair of Proposition 2.11: for any $\tau \in \mathrm{Sym}_0(A)$ and $a \in A$,
$\tau(a) \in \mathrm{Soc}(A, \tau^{-1})$ if and only if $a \in \mathrm{Soc}(A, \tau)$. -/
theorem mem_socle_inv_iff (τ : symo A) (a : A) : τ.1 a ∈ socle τ⁻¹ ↔ a ∈ socle τ := by
  simp only [mem_socle_iff, symo_inv_apply, Equiv.symm_apply_apply]
  constructor
  · intro h b
    have h1 := h (τ.1 b)
    rw [Equiv.symm_apply_apply] at h1
    exact ((Equiv.symm_apply_eq τ.1).mp h1).symm
  · intro h c
    have h1 := h (τ.1.symm c)
    rw [Equiv.apply_symm_apply] at h1
    exact (Equiv.symm_apply_eq τ.1).mpr h1.symm

/-- Sharp repair of Proposition 2.11: for any $\tau \in \mathrm{Sym}_0(A)$,
$\mathrm{Soc}(A, \tau^{-1}) = \tau(\mathrm{Soc}(A, \tau))$. -/
theorem socle_inv_eq_image (τ : symo A) :
    (socle τ⁻¹ : Set A) = τ.1 '' (socle τ : Set A) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_image]
  constructor
  · intro hx
    refine ⟨τ.1.symm x, ?_, Equiv.apply_symm_apply τ.1 x⟩
    rw [← mem_socle_inv_iff τ]
    rwa [Equiv.apply_symm_apply]
  · rintro ⟨a, ha, rfl⟩
    exact (mem_socle_inv_iff τ a).mpr ha

/-- Counterexample to the literal statement $\mathrm{Soc}(A, \tau^{-1}) =
\tau^{-1}(\mathrm{Soc}(A, \tau))$ of Proposition 2.11, realized by Example 2.10 on
$\mathrm{ZMod}\,3 \times \mathrm{ZMod}\,3$: here $(2, 2) = \tau^{-1}(0, 2) \in
\tau^{-1}(\mathrm{Soc}(A, \tau))$, whereas $(2, 2) \notin \mathrm{Soc}(A, \tau^{-1})$. -/
theorem prop_inv_tau_literal_counterexample :
    ∃ τ : symo (ZMod 3 × ZMod 3),
      (socle τ⁻¹ : Set (ZMod 3 × ZMod 3)) ≠
        τ⁻¹.1 '' (socle τ : Set (ZMod 3 × ZMod 3)) := by
  refine ⟨example210Tau, fun h ↦ ?_⟩
  have hmem : (2, 2) ∈ example210Tau⁻¹.1 '' (socle example210Tau : Set (ZMod 3 × ZMod 3)) :=
    ⟨(0, 2), (mem_socle_example210Tau_iff (0, 2)).mpr rfl, rfl⟩
  rw [← h, socle_inv_eq_image] at hmem
  rcases hmem with ⟨a, ha, haeq⟩
  have ha0 : a.1 = 0 := (mem_socle_example210Tau_iff a).mp ha
  have hval : a = (2, 1) := by
    apply example210Tau.1.injective
    exact haeq
  rw [hval] at ha0
  exact absurd ha0 (by decide)

private theorem addSubgroup_eq_of_card_eq [Finite A] [IsAddCyclic A]
    {H₁ H₂ : AddSubgroup A} (hcard : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  obtain ⟨g, hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp ‹IsAddCyclic A›
  obtain ⟨i, rfl⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top hg H₁
  obtain ⟨j, rfl⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top hg H₂
  have hpos : 0 < Nat.card (AddSubgroup.zmultiples (i • g)) := Nat.card_pos
  have hidx : (AddSubgroup.zmultiples (i • g)).index = (AddSubgroup.zmultiples (j • g)).index := by
    have h1 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (i • g))
    have h2 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (j • g))
    rw [hcard] at h1
    exact Nat.eq_of_mul_eq_mul_left (hcard ▸ hpos) (h1.trans h2.symm)
  rw [AddSubgroup.index_zmultiples_zsmul hg, AddSubgroup.index_zmultiples_zsmul hg] at hidx
  exact (AddSubgroup.zmultiples_eq_zmultiples_iff' g i j).mpr hidx

/-- For a finite cyclic group $A$ and any $\tau \in \mathrm{Sym}_0(A)$,
$\tau(\mathrm{Soc}(A, \tau)) = \mathrm{Soc}(A, \tau)$ (key step in Proposition 2.12). -/
theorem image_socle_eq_self_of_isAddCyclic [Finite A] [IsAddCyclic A] (τ : symo A) :
    τ.1 '' (socle τ : Set A) = (socle τ : Set A) := by
  let f : socle τ →+ A :=
    { toFun := fun x ↦ τ.1 x.1
      map_zero' := symo_apply_zero τ
      map_add' := fun x y ↦ (mem_socle_iff.mp y.2) x.1 }
  have hfinj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (τ.1.injective hxy)
  have hrange : (f.range : Set A) = τ.1 '' (socle τ : Set A) := by
    ext a
    simp only [SetLike.mem_coe, AddMonoidHom.mem_range, Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩⟩
  have hcard : Nat.card f.range = Nat.card (socle τ) :=
    Nat.card_congr (Equiv.ofBijective (fun x : socle τ ↦ (⟨f x, ⟨x, rfl⟩⟩ : f.range))
      ⟨fun x y h ↦ hfinj (congrArg Subtype.val h), fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).symm
  have heq : f.range = socle τ := addSubgroup_eq_of_card_eq hcard
  rw [← hrange, heq]

/-- For a finite cyclic group $A$ and any $\tau \in \mathrm{Sym}_0(A)$ and $k \in \mathbb{N}$,
$\mathrm{Soc}(A, \tau) \le \mathrm{Soc}(A, \tau^k)$ (Proposition 2.12, first part). -/
theorem socle_le_socle_pow [Finite A] [IsAddCyclic A] (τ : symo A) (k : ℕ) :
    socle τ ≤ socle (τ ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, socle_one]
    exact le_top
  | succ k ih =>
    intro a ha
    rw [mem_socle_iff]
    intro b
    rw [pow_succ, symo_mul_apply, symo_mul_apply, symo_mul_apply, mem_socle_iff.mp ha b]
    have hτa : τ.1 a ∈ socle τ := by
      have hmem : τ.1 a ∈ τ.1 '' (socle τ : Set A) := Set.mem_image_of_mem τ.1 ha
      rwa [image_socle_eq_self_of_isAddCyclic τ] at hmem
    exact mem_socle_iff.mp (ih hτa) (τ.1 b)

/-- For a finite cyclic group $A$, if $k$ is coprime to the order of $\tau \in \mathrm{Sym}_0(A)$,
then $\mathrm{Soc}(A, \tau^k) = \mathrm{Soc}(A, \tau)$ (Proposition 2.12, second part). -/
theorem socle_pow_eq_of_coprime [Finite A] [IsAddCyclic A] (τ : symo A) {k : ℕ}
    (hk : Nat.Coprime k (orderOf τ)) : socle (τ ^ k) = socle τ := by
  have hfin : Finite (symo A) := Subtype.finite
  have hpos : 0 < orderOf τ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite τ)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h1
  · have hτ1 : τ = 1 := orderOf_eq_one_iff.mp h1.symm
    subst hτ1
    simp
  · obtain ⟨h, _, hh⟩ := Nat.exists_mul_mod_eq_one_of_coprime hk h1
    have hpow : (τ ^ k) ^ h = τ := by
      rw [← pow_mul, ← pow_mod_orderOf, hh, pow_one]
    apply le_antisymm
    · calc
        socle (τ ^ k) ≤ socle ((τ ^ k) ^ h) := socle_le_socle_pow (τ ^ k) h
        _ = socle τ := by rw [hpow]
    · exact socle_le_socle_pow τ k

/-- For a finite cyclic group $A$, if $\tau$ is a counterexample and $k$ is coprime to the order of
$\tau$, then $\tau^k$ is also a counterexample (Corollary 2.13). -/
theorem isCounterexample_pow_of_coprime [Finite A] [IsAddCyclic A] {τ : symo A}
    (hτ : IsCounterexample τ) {k : ℕ} (hk : Nat.Coprime k (orderOf τ)) :
    IsCounterexample (τ ^ k) := by
  rw [isCounterexample_iff] at hτ ⊢
  rcases hτ with ⟨hsocτ, σ, hσ, hsocσ⟩
  refine ⟨by rw [socle_pow_eq_of_coprime τ hk, hsocτ], σ, ?_, hsocσ⟩
  rw [mem_autMag_comm] at hσ ⊢
  exact (autMag σ).pow_mem hσ k

/-! ### Section 2.7: Restatement of Conjecture 1.2 for $|A|$ prime (Proposition 2.14) -/

section PrimeOrder

/-- Restatement of Conjecture 1.2 for a pair $(A, \tau)$ when $|A|$ is prime: Conjecture 1.2 holds
for $(A, \tau)$ if and only if $\mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ consists of all
$\sigma \in \mathrm{Sym}_0(A)$ commuting with $\tau$ when $\tau \in \mathrm{Aut}_{\mathrm{gp}}(A)$,
and of all $\sigma \in \mathrm{Aut}_{\mathrm{gp}}(A)$ commuting with $\tau$ when
$\tau \notin \mathrm{Aut}_{\mathrm{gp}}(A)$ (Proposition 2.14). -/
theorem conjectureHoldsForPair_prime_iff (hp : Nat.Prime (Nat.card A)) (τ : symo A)
    [Decidable (τ ∈ addAutSubgroup A)] :
    ConjectureHoldsForPair τ ↔
      ∀ σ : symo A,
        σ ∈ autMag τ ↔
          (if τ ∈ addAutSubgroup A then True else σ ∈ addAutSubgroup A) ∧ Commute τ σ := by
  have : Fact (Nat.card A).Prime := ⟨hp⟩
  have : Finite A := Nat.finite_of_card_ne_zero hp.ne_zero
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
  have htop_ne_bot : (⊤ : AddSubgroup A) ≠ ⊥ := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    have hmem : x ∈ (⊥ : AddSubgroup A) := h ▸ AddSubgroup.mem_top x
    exact hx (AddSubgroup.mem_bot.mp hmem)
  by_cases hτ : τ ∈ addAutSubgroup A
  · simp only [hτ, ↓reduceIte, true_and]
    have hsocτ : socle τ ≠ ⊥ := by
      rw [socle_eq_top_iff.mpr hτ]
      exact htop_ne_bot
    constructor
    · intro _ σ
      rw [autMag_of_mem_addAut hτ]
      exact ⟨Commute.symm, Commute.symm⟩
    · intro _
      rw [conjectureHoldsForPair_iff]
      intro σ _
      exact Or.inl hsocτ
  · simp only [hτ, ↓reduceIte]
    have hsocτ : socle τ = ⊥ := by
      rcases AddSubgroup.eq_bot_or_eq_top_of_prime_card (socle τ) with h | h
      · exact h
      · exact absurd (socle_eq_top_iff.mp h) hτ
    constructor
    · intro hconj σ
      constructor
      · intro hσ
        refine ⟨?_, (commute_of_mem_autMag hσ).symm⟩
        rcases (conjectureHoldsForPair_iff τ).mp hconj σ hσ with hne | hne
        · exact absurd hsocτ hne
        · rcases AddSubgroup.eq_bot_or_eq_top_of_prime_card (socle σ) with h | h
          · exact absurd h hne
          · exact socle_eq_top_iff.mp h
      · rintro ⟨hσaut, hcomm⟩
        rw [mem_autMag_comm]
        exact (autMag_of_mem_addAut hσaut τ).mpr hcomm
    · intro hdesc
      rw [conjectureHoldsForPair_iff]
      intro σ hσ
      have hσaut : σ ∈ addAutSubgroup A := ((hdesc σ).mp hσ).1
      right
      rw [socle_eq_top_iff.mpr hσaut]
      exact htop_ne_bot

/-- Two-branch subgroup-equality form of Proposition 2.14. -/
theorem conjectureHoldsForPair_prime_iff_eq (hp : Nat.Prime (Nat.card A)) (τ : symo A)
    [Decidable (τ ∈ addAutSubgroup A)] :
    ConjectureHoldsForPair τ ↔
      autMag τ =
        if τ ∈ addAutSubgroup A then Subgroup.centralizer {τ}
        else addAutSubgroup A ⊓ Subgroup.centralizer {τ} := by
  rw [conjectureHoldsForPair_prime_iff hp τ]
  by_cases hτ : τ ∈ addAutSubgroup A
  · simp only [hτ, ↓reduceIte, true_and, SetLike.ext_iff, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq]
    rfl
  · simp only [hτ, ↓reduceIte, SetLike.ext_iff, Subgroup.mem_inf, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq]
    rfl

/-- Decidability-free two-branch form of Proposition 2.14. -/
theorem conjectureHoldsForPair_prime_iff_cases (hp : Nat.Prime (Nat.card A)) (τ : symo A) :
    ConjectureHoldsForPair τ ↔
      (τ ∈ addAutSubgroup A → autMag τ = Subgroup.centralizer {τ}) ∧
        (τ ∉ addAutSubgroup A → autMag τ = addAutSubgroup A ⊓ Subgroup.centralizer {τ}) := by
  classical
  rw [conjectureHoldsForPair_prime_iff_eq hp τ]
  by_cases hτ : τ ∈ addAutSubgroup A
  · simp [hτ]
  · simp [hτ]

end PrimeOrder

end BasicProps

end Papers.arxiv_2609_20028
