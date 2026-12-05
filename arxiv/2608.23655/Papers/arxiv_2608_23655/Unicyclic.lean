module

public import Papers.arxiv_2608_23655.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Tushar Parab, Tarkeshwar Singh,
   Mukesh Kumar Nagar, "On Spectra of $\mathbb{T}$-Gain Digraphs", arXiv:2608.23655,
   https://arxiv.org/abs/2608.23655. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Spectra and Cospectrality of Directed Cycles and Unicyclic $\mathbb{T}$-Gain Digraphs

Formalizes Section 4 (`main-5.tex:542-655`) of *"On Spectra of $\mathbb{T}$-Gain Digraphs"*
(`arXiv:2608.23655`):
- **Theorem 4.1 (`thm:cycle-spectrum`) & Corollary 4.2 (`cor:cycle-cospectral`)**:
  characteristic polynomial $\lambda^n - \varphi(C)$, simple-root spectrum, $\rho(\Phi) = 1$,
  `Digraph.directedCycle n` specializations, and `directedCycle_cospectral_iff`.
- **Definition 4.3 & Erratum #4**: `IsUnicyclicDirected`, `SimpleGraph.IsUnicyclic` bridge,
  `Fin 4` outward-tree counterexample, and SCC decomposition for $\ell \ge 3$ and $\ell = 2$.
- **Theorem 4.4 & Corollary 4.5 (`cor:unicyclic-cospectral`)**: $\lambda^{n-\ell}
  (\lambda^\ell - \varphi(C))$, spectrum, multiplicities, $\rho(\Phi) = 1$, and
  `unicyclic_cospectral_iff`. -/

public section

open Finset Function Complex Polynomial
open scoped Matrix

namespace Papers.arxiv_2608_23655

section DirectedCycles

variable {V : Type*}

private lemma finRotate_val {n : ℕ} [NeZero n] (k : Fin n) :
    (finRotate n k).1 = (k.1 + 1) % n := by
  rw [finRotate_apply, Fin.val_add, Fin.val_one' n]; rcases eq_or_ne n 1 with rfl | _ <;>
    [simp; rw [Nat.mod_eq_of_lt (by have := NeZero.pos n; omega : 1 < n)]]

private lemma finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) [NeZero n] (x : Fin n) :
    finRotate n x ≠ x := fun h ↦ by
  have hv := congrArg Fin.val h; rw [finRotate_val] at hv; by_cases hlt : x.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have := x.isLt; rw [show x.1 + 1 = n by omega, Nat.mod_self] at hv; omega

private lemma finRotate_symm_ne_self {n : ℕ} (hn : 2 ≤ n) [NeZero n] (i : Fin n) :
    (finRotate n)⁻¹ i ≠ i := fun h ↦ finRotate_ne_self hn i <|
  (congrArg (finRotate n) h.symm).trans ((finRotate n).apply_symm_apply i)

private noncomputable def cycleListEquiv [Fintype V] (C : List V) (hnd : C.Nodup)
    (hlen : C.length = Fintype.card V) : Fin (Fintype.card V) ≃ V :=
  let f : Fin (Fintype.card V) → V := fun i ↦ C[i.1]'(by omega)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun _ _ hEq ↦ Fin.ext <|
    Fin.mk.inj <| (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨_, by omega⟩)
      (a₂ := ⟨_, by omega⟩) hEq, Fintype.card_fin _⟩)

private lemma listGain_eq_prod_fin {φ : V → V → Circle} : ∀ (a : V) (L : List V),
    listGain φ (a :: L) = ∏ i : Fin L.length,
      φ ((a :: L)[i.1]'(Nat.lt_succ_of_lt i.2)) ((a :: L)[i.1 + 1]'(Nat.succ_lt_succ i.2))
  | _, [] => by simp | _, b :: t => by
    rw [listGain_cons_cons, listGain_eq_prod_fin b t]; symm
    simp only [List.length_cons, Fin.prod_univ_succ]; rfl

private lemma cycleGain_eq_prod_fin [Fintype V] (Φ : TGainDigraph V) {C : List V}
    (hne : C ≠ []) (hnd : C.Nodup) (hlen : C.length = Fintype.card V) : cycleGain Φ C =
      ∏ i : Fin (Fintype.card V), Φ.gain (cycleListEquiv C hnd hlen i)
        (cycleListEquiv C hnd hlen (finRotate (Fintype.card V) i)) := by
  cases C with | nil => exact absurd rfl hne | cons v₀ rest =>
  have : NeZero (Fintype.card V) := ⟨(hlen ▸ List.length_pos_of_ne_nil hne).ne'⟩
  have hlen' : rest.length + 1 = Fintype.card V := by simpa using hlen
  rw [cycleGain_cons, List.cons_append, listGain_eq_prod_fin,
    ← Equiv.prod_comp (finCongr (by simpa using hlen)).symm]
  refine prod_congr rfl fun i _ ↦ congrArg₂ Φ.gain ?_ ?_
  · change ((v₀ :: rest) ++ [v₀])[i.1]'(by simp; omega) = _
    rw [List.getElem_append_left (by simp; omega)]; rfl
  · change ((v₀ :: rest) ++ [v₀])[i.1 + 1]'(by simp; omega) = _
    by_cases hstep : i.1 + 1 < Fintype.card V
    · rw [List.getElem_append_left (by simp; omega)]; congr 1
      rw [finRotate_val, Nat.mod_eq_of_lt hstep]
    · have hf : (finRotate (Fintype.card V) i).1 = 0 := by
        rw [finRotate_val, show i.1 + 1 = Fintype.card V by omega, Nat.mod_self]
      rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_cons,
        show i.1 + 1 - (rest.length + 1) = 0 by omega, List.getElem_singleton]
      change v₀ = (v₀ :: rest)[(finRotate (Fintype.card V) i).1]'(by omega); simp only [hf]; rfl

private lemma directedCycle_adj_iff_cycleListEquiv [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hC : D.IsDirectedCycle C) (hlen : C.length = Fintype.card V)
    (harcs : D.arcCount = Fintype.card V) (i j : Fin (Fintype.card V)) :
    D.Adj (cycleListEquiv C hC.nodup hlen i) (cycleListEquiv C hC.nodup hlen j) ↔
      j = finRotate (Fintype.card V) i := by
  classical
  have h2 : 2 ≤ Fintype.card V := hlen ▸ hC.two_le_length_of_isLoopless hloop
  have : NeZero (Fintype.card V) := ⟨by omega⟩; let e := cycleListEquiv C hC.nodup hlen
  have hstep (k : Fin (Fintype.card V)) : D.Adj (e k) (e (finRotate (Fintype.card V) k)) := by
    change D.Adj (C[k.1]'(by omega)) (C[(finRotate (Fintype.card V) k).1]'(by omega))
    by_cases hk : k.1 + 1 < Fintype.card V
    · simp_rw [finRotate_val, Nat.mod_eq_of_lt hk]
      exact List.isChain_iff_getElem.mp hC.isChain k.1 (by omega)
    · simp_rw [finRotate_val, show k.1 + 1 = Fintype.card V by omega, Nat.mod_self]
      rw [show C[k.1]'(by omega) = C.getLast hC.ne_nil from by
          rw [List.getLast_eq_getElem]; congr 1; omega,
        ← List.head_eq_getElem_zero hC.ne_nil]; exact hC.adj_getLast_head
  refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ hstep i⟩
  let S := univ.image fun k : Fin (Fintype.card V) ↦ (e k, e (finRotate (Fintype.card V) k))
  have hSA : S ⊆ univ.filter fun p : V × V ↦ D.Adj p.1 p.2 := fun p hp ↦ by
    rcases mem_image.mp hp with ⟨k, _, rfl⟩; exact mem_filter.mpr ⟨mem_univ _, hstep k⟩
  have hScard : S.card = (univ.filter fun p : V × V ↦ D.Adj p.1 p.2).card := by
    rw [card_image_of_injective _ (fun _ _ h ↦ e.injective (congrArg Prod.fst h)),
      card_univ, Fintype.card_fin, ← harcs, Digraph.arcCount_eq_card_filter D]
  have hmem : (e i, e j) ∈ S :=
    (eq_of_subset_of_card_le hSA hScard.ge).symm ▸ mem_filter.mpr ⟨mem_univ _, hadj⟩
  obtain ⟨k, _, hk⟩ := mem_image.mp hmem; exact (e.injective (congrArg Prod.snd hk)).symm.trans
    (congrArg _ (e.injective (congrArg Prod.fst hk)))

private lemma finRotate_iterate_val {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n) :
    ((finRotate n)^[k] x).1 = (x.1 + k) % n := by induction k generalizing x with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih => rw [iterate_succ_apply', finRotate_val, ih, Nat.mod_add_mod, add_assoc]

private lemma perm_eq_one_or_finRotate_symm {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i : Fin n, π i = i ∨ π i = (finRotate n)⁻¹ i) : π = 1 ∨ π = (finRotate n)⁻¹ := by
  by_cases hrot : π = (finRotate n)⁻¹
  · exact .inr hrot
  left; obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, π i₀ ≠ (finRotate n)⁻¹ i₀ := by
    by_contra hall; push Not at hall; exact hrot (Equiv.ext hall)
  have hfix0 : π i₀ = i₀ := (hπ i₀).resolve_right hi₀; have : NeZero n := ⟨by omega⟩
  have hstep (x : Fin n) (hx : π x = x) : π (finRotate n x) = finRotate n x := by
    refine (hπ _).resolve_right fun h2 ↦ ?_
    change π (finRotate n x) = (finRotate n).symm (finRotate n x) at h2
    rw [Equiv.symm_apply_apply] at h2
    exact finRotate_ne_self hn x (π.injective (h2.trans hx.symm))
  have hiter (k : ℕ) : π ((finRotate n)^[k] i₀) = (finRotate n)^[k] i₀ :=
    Nat.rec hfix0 (fun _ ih ↦ by rw [iterate_succ_apply']; exact hstep _ ih) k
  ext v; let k : ℕ := (v.1 + n - i₀.1) % n
  have htarget : (finRotate n)^[k] i₀ = v := Fin.ext (by
    rw [finRotate_iterate_val, Nat.add_mod_mod]; have := v.isLt; have := i₀.isLt
    rw [show i₀.1 + (v.1 + n - i₀.1) = v.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ‹_›])
  exact congrArg Fin.val (htarget ▸ hiter k)

/-- **Theorem 4.1 (`thm:cycle-spectrum`, characteristic polynomial)**: for any $\mathbb{T}$-gain
digraph $\Phi$ whose underlying digraph is a directed cycle $C$ spanning $V$ with no extra arcs,
$p_{A(\Phi)}(\lambda) = \lambda^n - \varphi(C)$. -/
theorem directedCycle_charpoly [Fintype V] [DecidableEq V] {Φ : TGainDigraph V} {C : List V}
    (hC : Φ.digraph.IsDirectedCycle C) (hlen : C.length = Fintype.card V)
    (harcs : Φ.digraph.arcCount = Fintype.card V) :
    (gainAdjMatrix Φ).charpoly = X ^ Fintype.card V - Polynomial.C (cycleGain Φ C : ℂ) := by
  classical
  have h2 : 2 ≤ Fintype.card V := hlen ▸ hC.two_le_length_of_isLoopless Φ.loopless
  have : NeZero (Fintype.card V) := ⟨by omega⟩; let e := cycleListEquiv C hC.nodup hlen
  let M := (gainAdjMatrix Φ).reindex e.symm e.symm
  rw [← Matrix.charpoly_reindex e.symm (gainAdjMatrix Φ), Matrix.charpoly, Matrix.det_apply']
  have hzero : ∀ π ∈ (univ : Finset (Equiv.Perm (Fin (Fintype.card V)))),
      π ∉ ({1, (finRotate (Fintype.card V))⁻¹} : Finset _) →
        ((Equiv.Perm.sign π : ℤ) : ℂ[X]) * ∏ i, Matrix.charmatrix M (π i) i = 0 := by
    intro π _ hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
    have hnot_all : ¬ ∀ i, π i = i ∨ π i = (finRotate (Fintype.card V))⁻¹ i := fun hall ↦
      (perm_eq_one_or_finRotate_symm h2 π hall).elim hnot.1 hnot.2
    push Not at hnot_all; obtain ⟨i, hi1, hi2⟩ := hnot_all
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) ?_)
    have hnadj : ¬ Φ.digraph.Adj (e (π i)) (e i) := fun h ↦ hi2 <|
      (Equiv.symm_apply_apply _ (π i)).symm.trans (congrArg (finRotate (Fintype.card V)).symm
        ((directedCycle_adj_iff_cycleListEquiv Φ.loopless hC hlen harcs (π i) i).mp h).symm)
    rw [Matrix.charmatrix_apply_ne _ _ _ hi1]; simp [M, hnadj]
  rw [← sum_subset (subset_univ ({1, (finRotate (Fintype.card V))⁻¹} : Finset _)) hzero,
    sum_pair (fun h ↦ finRotate_symm_ne_self h2 0 (DFunLike.congr_fun h 0).symm)]
  have hterm1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (Fintype.card V))) : ℤ) : ℂ[X]) *
      ∏ i, Matrix.charmatrix M ((1 : Equiv.Perm (Fin (Fintype.card V))) i) i =
        X ^ Fintype.card V := by simp [Matrix.charmatrix_apply_eq, M, Φ.loopless.not_adj_self]
  have hterm2 : ((Equiv.Perm.sign ((finRotate (Fintype.card V))⁻¹) : ℤ) : ℂ[X]) *
      ∏ i, Matrix.charmatrix M ((finRotate (Fintype.card V))⁻¹ i) i =
        -Polynomial.C (cycleGain Φ C : ℂ) := by
    let gHom : Circle →* ℂ[X] := ⟨⟨fun z ↦ Polynomial.C (z : ℂ), by simp⟩, fun _ _ ↦ by simp⟩
    have hprod_entry (i : Fin (Fintype.card V)) :
        Matrix.charmatrix M ((finRotate (Fintype.card V))⁻¹ i) i =
          -gHom (Φ.gain (e ((finRotate (Fintype.card V))⁻¹ i)) (e i)) := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (finRotate_symm_ne_self h2 i)]
      have hadj : Φ.digraph.Adj (e ((finRotate (Fintype.card V))⁻¹ i)) (e i) :=
        (directedCycle_adj_iff_cycleListEquiv Φ.loopless hC hlen harcs _ i).mpr
          ((Equiv.apply_symm_apply (finRotate (Fintype.card V)) i).symm)
      dsimp only [M]; rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        gainAdjMatrix_apply_of_adj hadj]; rfl
    simp_rw [hprod_entry, prod_neg, card_univ, Fintype.card_fin, ← map_prod]
    have hcg : (∏ i, Φ.gain (e ((finRotate (Fintype.card V))⁻¹ i)) (e i)) = cycleGain Φ C := by
      rw [← Equiv.prod_comp (finRotate (Fintype.card V)),
        cycleGain_eq_prod_fin Φ hC.ne_nil hC.nodup hlen]; exact prod_congr rfl fun j _ ↦ by
        change Φ.gain (e ((finRotate _).symm (finRotate _ j))) _ = _
        rw [Equiv.symm_apply_apply]
    rw [hcg, Equiv.Perm.sign_inv, sign_finRotate]; push_cast
    rw [← mul_assoc, ← pow_add, show Fintype.card V - 1 + Fintype.card V =
      2 * (Fintype.card V - 1) + 1 by omega, pow_add, pow_mul,
      show (-1 : ℂ[X]) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_one, neg_one_mul]; rfl
  rw [hterm1, hterm2, sub_eq_add_neg]

/-- **Theorem 4.1 (`thm:cycle-spectrum`, spectrum)**: for a $\mathbb{T}$-gain directed cycle
$\Phi$, $\mathrm{spec}(A(\Phi)) = \{\lambda \in \mathbb{C} : \lambda^n = \varphi(C)\}$. -/
theorem directedCycle_spectrum [Fintype V] [DecidableEq V] {Φ : TGainDigraph V} {C : List V}
    (hC : Φ.digraph.IsDirectedCycle C) (hlen : C.length = Fintype.card V)
    (harcs : Φ.digraph.arcCount = Fintype.card V) :
    spectrum ℂ (gainAdjMatrix Φ) = {z : ℂ | z ^ Fintype.card V = (cycleGain Φ C : ℂ)} := by
  ext z; rw [Matrix.mem_spectrum_iff_isRoot_charpoly, directedCycle_charpoly hC hlen harcs]
  simp [IsRoot, sub_eq_zero]

private lemma exists_pow_eq_circle {m : ℕ} (hm : 0 < m) (g : Circle) : ∃ z₀ : ℂ, z₀ ^ m = g :=
  let ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root (X ^ m - Polynomial.C (g : ℂ))
    (by rw [degree_X_pow_sub_C hm]; exact_mod_cast hm.ne')
  ⟨z₀, by simpa [IsRoot, sub_eq_zero] using hz₀⟩

private theorem norm_eq_one_of_pow_eq_circle {n : ℕ} (hn : 0 < n) {z : ℂ} {g : Circle}
    (hz : z ^ n = (g : ℂ)) : ‖z‖ = 1 := (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp
  (by rw [← norm_pow, hz, Circle.norm_coe, one_pow])

private theorem specRadius_eq_one_of_spectrum_subset [Fintype V] [DecidableEq V]
    {M : Matrix V V ℂ} (hne : ∃ z ∈ spectrum ℂ M, ‖z‖ = 1)
    (hle : ∀ z ∈ spectrum ℂ M, ‖z‖ ≤ 1) : specRadius M = 1 := by
  rw [specRadius_def, spectralRadius_eq_of_unital]; obtain ⟨z₀, hz₀, hnorm⟩ := hne
  rw [le_antisymm (iSup₂_le fun k hk ↦ by exact_mod_cast hle k hk) ((by simp [show ‖z₀‖₊ = 1 from
    NNReal.coe_injective (by simpa using hnorm)] : (1 : ENNReal) = ‖z₀‖₊).trans_le
    (le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ENNReal)) z₀ hz₀))]; simp

private lemma rootMultiplicity_X_pow_sub_circle {m : ℕ} (hm : 2 ≤ m) (g : Circle) {z : ℂ}
    (hz : z ^ m = (g : ℂ)) : (X ^ m - Polynomial.C (g : ℂ)).rootMultiplicity z = 1 := by
  have hsep : (X ^ m - Polynomial.C (g : ℂ)).Separable :=
    separable_X_pow_sub_C (g : ℂ) (Nat.cast_ne_zero.mpr (by omega)) g.coe_ne_zero
  have hne : (X ^ m - Polynomial.C (g : ℂ)) ≠ 0 := fun h0 ↦ by
    have := congrArg natDegree h0; rw [natDegree_X_pow_sub_C, natDegree_zero] at this; omega
  exact le_antisymm (rootMultiplicity_le_one_of_separable hsep z)
    ((rootMultiplicity_pos hne).mpr (by simp [IsRoot, hz]))

/-- **Theorem 4.1**: every $\mathbb{T}$-gain directed cycle has spectral radius `1`. -/
theorem directedCycle_specRadius [Fintype V] {Φ : TGainDigraph V} {C : List V}
    (hC : Φ.digraph.IsDirectedCycle C) (hlen : C.length = Fintype.card V)
    (harcs : Φ.digraph.arcCount = Fintype.card V) : specRadius (gainAdjMatrix Φ) = 1 := by
  classical
  have h2 : 2 ≤ Fintype.card V := hlen ▸ hC.two_le_length_of_isLoopless Φ.loopless
  have hspec := directedCycle_spectrum hC hlen harcs
  obtain ⟨z₀, hz₀⟩ := exists_pow_eq_circle (by omega : 0 < Fintype.card V) (cycleGain Φ C)
  exact specRadius_eq_one_of_spectrum_subset
    ⟨z₀, hspec ▸ hz₀, norm_eq_one_of_pow_eq_circle (by omega) hz₀⟩
    fun z hz ↦ (norm_eq_one_of_pow_eq_circle (by omega) (hspec ▸ hz)).le

/-- Every characteristic polynomial root of a $\mathbb{T}$-gain directed cycle is simple. -/
theorem directedCycle_charpoly_roots_nodup [Fintype V] [DecidableEq V] {Φ : TGainDigraph V}
    {C : List V} (hC : Φ.digraph.IsDirectedCycle C) (hlen : C.length = Fintype.card V)
    (harcs : Φ.digraph.arcCount = Fintype.card V) : (gainAdjMatrix Φ).charpoly.roots.Nodup := by
  have h2 : 2 ≤ Fintype.card V := hlen ▸ hC.two_le_length_of_isLoopless Φ.loopless
  rw [directedCycle_charpoly hC hlen harcs]; exact nodup_roots (separable_X_pow_sub_C
    (cycleGain Φ C : ℂ) (Nat.cast_ne_zero.mpr (by omega)) (cycleGain Φ C).coe_ne_zero)

/-- Every eigenvalue of a $\mathbb{T}$-gain directed cycle has algebraic multiplicity `1`. -/
theorem directedCycle_charpoly_rootMultiplicity [Fintype V] [DecidableEq V] {Φ : TGainDigraph V}
    {C : List V} (hC : Φ.digraph.IsDirectedCycle C) (hlen : C.length = Fintype.card V)
    (harcs : Φ.digraph.arcCount = Fintype.card V) {z : ℂ}
    (hz : z ^ Fintype.card V = (cycleGain Φ C : ℂ)) :
    (gainAdjMatrix Φ).charpoly.rootMultiplicity z = 1 :=
  (directedCycle_charpoly hC hlen harcs).symm ▸ rootMultiplicity_X_pow_sub_circle
    (hlen ▸ hC.two_le_length_of_isLoopless Φ.loopless) _ hz

/-- Multiset root-count form of `directedCycle_charpoly_rootMultiplicity`. -/
theorem directedCycle_charpoly_roots_count [Fintype V] [DecidableEq V] {Φ : TGainDigraph V}
    {C : List V} (hC : Φ.digraph.IsDirectedCycle C) (hlen : C.length = Fintype.card V)
    (harcs : Φ.digraph.arcCount = Fintype.card V) {z : ℂ}
    (hz : z ^ Fintype.card V = (cycleGain Φ C : ℂ)) :
    (gainAdjMatrix Φ).charpoly.roots.count z = 1 :=
  (count_roots _).trans (directedCycle_charpoly_rootMultiplicity hC hlen harcs hz)

/-- `List.finRange n` is a directed cycle in `Digraph.directedCycle n` whenever `1 ≤ n`. -/
theorem isDirectedCycle_finRange_directedCycle {n : ℕ} (hn : 1 ≤ n) :
    (Digraph.directedCycle n).IsDirectedCycle (List.finRange n) :=
  ⟨fun h ↦ by have := congrArg List.length h; simp at this; omega, List.nodup_finRange n,
    List.isChain_iff_getElem.mpr fun i hi ↦ by
      simp [Digraph.directedCycle_adj, Nat.mod_eq_of_lt (by simp at hi; omega : i + 1 < n)],
    by simp [List.getLast_eq_getElem, List.head_eq_getElem_zero, Digraph.directedCycle_adj,
      show n - 1 + 1 = n by omega]⟩

/-- `Digraph.directedCycle n` has exactly `n` directed arcs for `1 ≤ n`. -/
theorem arcCount_directedCycle {n : ℕ} (hn : 1 ≤ n) : (Digraph.directedCycle n).arcCount = n := by
  classical
  have hout (i : Fin n) : (Digraph.directedCycle n).outDegree i = 1 := by
    rw [Digraph.outDegree_eq_card_filter, show (univ.filter fun j : Fin n ↦
        (Digraph.directedCycle n).Adj i j) = {⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩} from by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, Digraph.directedCycle_adj]
      exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩, card_singleton]
  rw [← Digraph.sum_outDegree_eq_arcCount]; simp [hout]

private lemma directedCycle_fin_data {n : ℕ} (hn : 2 ≤ n) {Φ : TGainDigraph (Fin n)}
    (hD : Φ.digraph = Digraph.directedCycle n) : Φ.digraph.IsDirectedCycle (List.finRange n) ∧
      (List.finRange n).length = Fintype.card (Fin n) ∧
      Φ.digraph.arcCount = Fintype.card (Fin n) :=
  ⟨hD ▸ isDirectedCycle_finRange_directedCycle (by omega), by simp,
    by rw [hD, arcCount_directedCycle (by omega), Fintype.card_fin]⟩

/-- Specialization of Theorem 4.1 (`charpoly`) to `Digraph.directedCycle n` (`n ≥ 2`). -/
theorem directedCycle_fin_charpoly {n : ℕ} (hn : 2 ≤ n) {Φ : TGainDigraph (Fin n)}
    (hD : Φ.digraph = Digraph.directedCycle n) :
    (gainAdjMatrix Φ).charpoly = X ^ n - Polynomial.C (cycleGain Φ (List.finRange n) : ℂ) :=
  let h := directedCycle_fin_data hn hD; by simpa using directedCycle_charpoly h.1 h.2.1 h.2.2

/-- Specialization of Theorem 4.1 (`spectrum`) to `Digraph.directedCycle n` (`n ≥ 2`). -/
theorem directedCycle_fin_spectrum {n : ℕ} (hn : 2 ≤ n) {Φ : TGainDigraph (Fin n)}
    (hD : Φ.digraph = Digraph.directedCycle n) :
    spectrum ℂ (gainAdjMatrix Φ) = {z : ℂ | z ^ n = (cycleGain Φ (List.finRange n) : ℂ)} :=
  let h := directedCycle_fin_data hn hD; by simpa using directedCycle_spectrum h.1 h.2.1 h.2.2

/-- Canonical specialization of Theorem 4.1 (`specRadius`) to `Digraph.directedCycle n`. -/
theorem directedCycle_fin_specRadius {n : ℕ} (hn : 2 ≤ n) {Φ : TGainDigraph (Fin n)}
    (hD : Φ.digraph = Digraph.directedCycle n) : specRadius (gainAdjMatrix Φ) = 1 :=
  let h := directedCycle_fin_data hn hD; directedCycle_specRadius h.1 h.2.1 h.2.2

/-- **Corollary 4.2 (`cor:cycle-cospectral`)**: two $\mathbb{T}$-gain directed cycles on the
same underlying cycle $C_n$ are cospectral if and only if their total cycle gains coincide. -/
theorem directedCycle_cospectral_iff [Fintype V] [DecidableEq V] {Φ₁ Φ₂ : TGainDigraph V}
    {C : List V} (hD : Φ₁.digraph = Φ₂.digraph) (hC : Φ₁.digraph.IsDirectedCycle C)
    (hlen : C.length = Fintype.card V) (harcs : Φ₁.digraph.arcCount = Fintype.card V) :
    AreCospectral (gainAdjMatrix Φ₁) (gainAdjMatrix Φ₂) ↔ cycleGain Φ₁ C = cycleGain Φ₂ C := by
  have h2 : 2 ≤ Fintype.card V := hlen ▸ hC.two_le_length_of_isLoopless Φ₁.loopless
  rw [areCospectral_iff, directedCycle_charpoly hC hlen harcs,
    directedCycle_charpoly (hD ▸ hC) hlen (hD ▸ harcs)]
  refine ⟨fun hpoly ↦ Circle.ext ?_, fun hg ↦ by rw [hg]⟩
  simpa [zero_pow (by omega : Fintype.card V ≠ 0)] using
    congrArg (fun p : ℂ[X] ↦ -(p.eval 0)) hpoly

/-- Canonical specialization of Corollary 4.2 to `Digraph.directedCycle n` (`n ≥ 2`). -/
theorem directedCycle_fin_cospectral_iff {n : ℕ} (hn : 2 ≤ n) {Φ₁ Φ₂ : TGainDigraph (Fin n)}
    (hD₁ : Φ₁.digraph = Digraph.directedCycle n) (hD₂ : Φ₂.digraph = Digraph.directedCycle n) :
    AreCospectral (gainAdjMatrix Φ₁) (gainAdjMatrix Φ₂) ↔
      cycleGain Φ₁ (List.finRange n) = cycleGain Φ₂ (List.finRange n) :=
  let h := directedCycle_fin_data hn hD₁
  directedCycle_cospectral_iff (hD₁.trans hD₂.symm) h.1 h.2.1 h.2.2

end DirectedCycles

section UnicyclicDefinitionAndStructure

variable {V : Type*}

/-- Definition 4.3 (`sec4`): a finite digraph $D$ is *unicyclic with directed cycle $C$* if $D$ is
loopless, weakly connected (`D.toSimpleGraphInclusive.Connected`), has $|V|$ directed arcs
(`D.arcCount = Fintype.card V`), and contains the directed cycle $C$. -/
def IsUnicyclicDirected [Fintype V] (D : Digraph V) (C : List V) : Prop :=
  D.IsLoopless ∧ D.toSimpleGraphInclusive.Connected ∧
    D.arcCount = Fintype.card V ∧ D.IsDirectedCycle C

theorem isUnicyclicDirected_def [Fintype V] (D : Digraph V) (C : List V) :
    IsUnicyclicDirected D C ↔ D.IsLoopless ∧ D.toSimpleGraphInclusive.Connected ∧
      D.arcCount = Fintype.card V ∧ D.IsDirectedCycle C := Iff.rfl

@[simp]
theorem isUnicyclicDirected_iff [Fintype V] (D : Digraph V) (C : List V) :
    IsUnicyclicDirected D C ↔ D.IsLoopless ∧ D.toSimpleGraphInclusive.Connected ∧
      D.arcCount = Fintype.card V ∧ D.IsDirectedCycle C := Iff.rfl

theorem IsUnicyclicDirected.isLoopless [Fintype V] {D : Digraph V} {C : List V}
    (h : IsUnicyclicDirected D C) : D.IsLoopless := h.1
theorem IsUnicyclicDirected.connected [Fintype V] {D : Digraph V} {C : List V}
    (h : IsUnicyclicDirected D C) : D.toSimpleGraphInclusive.Connected := h.2.1
theorem IsUnicyclicDirected.arcCount_eq [Fintype V] {D : Digraph V} {C : List V}
    (h : IsUnicyclicDirected D C) : D.arcCount = Fintype.card V := h.2.2.1
theorem IsUnicyclicDirected.isDirectedCycle [Fintype V] {D : Digraph V} {C : List V}
    (h : IsUnicyclicDirected D C) : D.IsDirectedCycle C := h.2.2.2
theorem IsUnicyclicDirected.two_le_length [Fintype V] {D : Digraph V} {C : List V}
    (h : IsUnicyclicDirected D C) : 2 ≤ C.length :=
  h.isDirectedCycle.two_le_length_of_isLoopless h.isLoopless
theorem IsUnicyclicDirected.length_le_card [Fintype V] {D : Digraph V} {C : List V}
    (h : IsUnicyclicDirected D C) : C.length ≤ Fintype.card V := by
  classical
  simpa [List.toFinset_card_of_nodup h.isDirectedCycle.nodup] using card_le_univ C.toFinset

/-- Bridge from `SimpleGraph.IsUnicyclic`: any orientation `D` of a unicyclic simple graph `G`
carrying a directed cycle `C` satisfies `IsUnicyclicDirected D C`. -/
theorem isUnicyclicDirected_of_isOrientationOf [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {C : List V} (hGD : D.IsOrientationOf G) (hG : G.IsUnicyclic)
    (hC : D.IsDirectedCycle C) : IsUnicyclicDirected D C :=
  ⟨hGD.isLoopless, hGD.toSimpleGraphInclusive_eq ▸ hG.1,
    hGD.arcCount_eq_card_edgeFinset.trans hG.2, hC⟩

private lemma toSimpleGraphInclusive_adj_of_adj {D : Digraph V} (hloop : D.IsLoopless)
    ⦃u v : V⦄ (h : D.Adj u v) : D.toSimpleGraphInclusive.Adj u v := ⟨hloop.ne_of_adj h, .inl h⟩

/-- **Erratum #4 witness (`main-5.tex:583`)**: on `Fin 4`, `D` with arcs `0 → 1 → 2 → 0` and
`0 → 3` is `IsUnicyclicDirected`, has `[0, 1, 2]` as unique directed cycle up to rotation, yet
`0 → 3` leaves the cycle and `3` reaches no cycle vertex. -/
theorem unicyclic_outward_tree_counterexample :
    let D : Digraph (Fin 4) := Digraph.ofArcSet {(0, 1), (1, 2), (2, 0), (0, 3)}
    IsUnicyclicDirected D [0, 1, 2] ∧
      (∀ [DecidableRel D.toSimpleGraphInclusive.Adj], D.toSimpleGraphInclusive.IsUnicyclic) ∧
      (∀ C' : List (Fin 4), D.IsDirectedCycle C' → ([0, 1, 2] : List (Fin 4)) ~r C') ∧
      D.Adj 0 3 ∧ (0 : Fin 4) ∈ ([0, 1, 2] : List (Fin 4)) ∧
      (3 : Fin 4) ∉ ([0, 1, 2] : List (Fin 4)) ∧
      ∀ v ∈ ([0, 1, 2] : List (Fin 4)), ¬ Relation.ReflTransGen D.Adj 3 v := by
  intro D
  have hD_adj (u v : Fin 4) : D.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) := by simp [D, Digraph.ofArcSet_adj, Prod.mk.injEq]
  have hloop : D.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [hD_adj] at hv
  have hor : D.IsOriented := fun u v huv hvu ↦ by
    fin_cases u <;> fin_cases v <;> simp [hD_adj] at huv hvu
  have hGconn : D.toSimpleGraphInclusive.Connected := ⟨fun u v ↦ by
    have hr0 (w : Fin 4) : D.toSimpleGraphInclusive.Reachable 0 w := by
      have ha {x y} (h : D.Adj x y) := (toSimpleGraphInclusive_adj_of_adj hloop h).reachable
      fin_cases w; exacts [.refl 0, ha ((hD_adj 0 1).mpr (by decide)),
        (ha ((hD_adj 2 0).mpr (by decide))).symm, ha ((hD_adj 0 3).mpr (by decide))]
    exact (hr0 u).symm.trans (hr0 v)⟩
  have hGuni : ∀ [DecidableRel D.toSimpleGraphInclusive.Adj],
      D.toSimpleGraphInclusive.IsUnicyclic := fun {_} ↦ ⟨hGconn, by
    have hedge (e : Sym2 (Fin 4)) : e ∈ D.toSimpleGraphInclusive.edgeSet ↔
        e ∈ ({s(0, 1), s(1, 2), s(2, 0), s(0, 3)} : Finset (Sym2 (Fin 4))) := by
      induction e using Sym2.inductionOn with | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Digraph.toSimpleGraphInclusive,
        SimpleGraph.fromRel_adj, hD_adj, mem_insert, mem_singleton, Sym2.eq_iff]
      revert u v; decide
    rw [SimpleGraph.edgeFinset_card, Fintype.card_congr (Equiv.subtypeEquivRight hedge),
      Fintype.card_coe]; decide⟩
  have hU : IsUnicyclicDirected D [0, 1, 2] := by
    classical
    exact isUnicyclicDirected_of_isOrientationOf ⟨hor, rfl⟩ hGuni
      ⟨List.cons_ne_nil _ _, by decide, by simp [List.isChain_cons_cons, hD_adj],
        (hD_adj 2 0).mpr (by decide)⟩
  have hno3 (a : Fin 4) : ¬ D.Adj 3 a := fun ha ↦ by fin_cases a <;> simp [hD_adj] at ha
  have huniq (C' : List (Fin 4)) (hC' : D.IsDirectedCycle C') :
      ([0, 1, 2] : List (Fin 4)) ~r C' := by
    have hnot3 : (3 : Fin 4) ∉ C' := fun hm ↦ by
      obtain ⟨i, hi, hi3⟩ := List.mem_iff_getElem.mp hm; by_cases hlt : i + 1 < C'.length
      · exact hno3 _ (hi3 ▸ List.isChain_iff_getElem.mp hC'.isChain i hlt)
      · exact hno3 _ ((by rw [List.getLast_eq_getElem]; simpa [show C'.length - 1 = i by omega]
          using hi3 : C'.getLast hC'.ne_nil = 3) ▸ hC'.adj_getLast_head)
    have hle3 : C'.length ≤ 3 := by
      rw [← List.toFinset_card_of_nodup hC'.nodup]
      refine (card_le_card (t := ({0, 1, 2} : Finset (Fin 4))) fun x hx ↦ ?_).trans (by decide)
      fin_cases x <;> first | decide | exact absurd (List.mem_toFinset.mp hx) hnot3
    rcases C' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> [exact absurd rfl hC'.ne_nil;
      (have := hC'.two_le_length_of_isLoopless hloop; simp at this);
      exact absurd hC'.adj_getLast_head (hor (by simpa using hC'.isChain)); skip;
      (simp only [List.length_cons] at hle3; omega)]
    have hab : D.Adj a b := (List.isChain_cons_cons.mp hC'.isChain).1
    have hbc : D.Adj b c :=
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hC'.isChain).2).1
    have hca : D.Adj c a := hC'.adj_getLast_head; rw [hD_adj] at hab hbc hca
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hbc with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩
    all_goals first | exact absurd hb (by decide) | exact ⟨0, by decide⟩ |
      exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
      (rcases hca with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact absurd hc (by decide))
  have h3 (x : Fin 4) (hx : Relation.ReflTransGen D.Adj 3 x) : x = 3 := by
    induction hx with | refl => rfl | tail _ hs ih => subst ih; exact absurd hs (hno3 _)
  exact ⟨hU, hGuni, huniq, (hD_adj 0 3).mpr (by decide), by simp, by simp,
    fun v hv hrv ↦ by rw [h3 v hrv] at hv; simp at hv⟩

private lemma toDigraph_arcCount [Fintype V] (G : SimpleGraph V) :
    G.toDigraph.arcCount = 2 * Nat.card G.edgeSet := by
  classical
  have hout (v : V) : G.toDigraph.outDegree v = G.degree v := by
    rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [← Digraph.sum_outDegree_eq_arcCount]; simp_rw [hout,
    G.sum_degrees_eq_twice_card_edges, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]

private lemma card_edgeSet_inclusive_add_strict [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) : Nat.card D.toSimpleGraphInclusive.edgeSet +
      Nat.card D.toSimpleGraphStrict.edgeSet = D.arcCount := by
  have hsup : D.toSimpleGraphInclusive.toDigraph = D ⊔ D.reverse := by
    ext u v; simp only [SimpleGraph.toDigraph_adj, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj, Digraph.sup_adj, Digraph.reverse_adj]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.elim hloop.ne_of_adj (hloop.ne_of_adj · |>.symm), h⟩⟩
  have hinf : D.toSimpleGraphStrict.toDigraph = D ⊓ D.reverse := by
    ext u v; simp only [SimpleGraph.toDigraph_adj, Digraph.toSimpleGraphStrict, Digraph.inf_adj,
      Digraph.reverse_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hloop.ne_of_adj h.1, h⟩⟩
  have hmod := Digraph.arcCount_sup_add_arcCount_inf D D.reverse
  rw [← hsup, ← hinf, toDigraph_arcCount, toDigraph_arcCount, Digraph.arcCount_reverse] at hmod
  omega

private def walkOfRel {G : SimpleGraph V} {R : V → V → Prop}
    (hle : ∀ ⦃x y : V⦄, R x y → G.Adj x y) :
    ∀ L : List V, L.IsChain R → ∀ hne : L ≠ [], G.Walk (L.head hne) (L.getLast hne)
  | [], _, hne => absurd rfl hne | [_], _, _ => .nil
  | _ :: b :: r, hch, _ => .cons (hle (List.isChain_cons_cons.mp hch).1)
      (walkOfRel hle (b :: r) (List.isChain_cons_cons.mp hch).2 (List.cons_ne_nil b r))

private lemma support_walkOfRel {G : SimpleGraph V} {R : V → V → Prop}
    (hle : ∀ ⦃x y : V⦄, R x y → G.Adj x y) :
    ∀ (L : List V) (hch : L.IsChain R) (hne : L ≠ []), (walkOfRel hle L hch hne).support = L
  | [], _, hne => absurd rfl hne | [_], _, _ => rfl
  | a :: b :: r, hch, _ =>
    congrArg (a :: ·) (support_walkOfRel hle (b :: r) (List.isChain_cons_cons.mp hch).2 _)

private lemma isCycle_walkOfChain_concat {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (h3 : 3 ≤ C.length) :
    ((walkOfRel (toSimpleGraphInclusive_adj_of_adj hloop) C hC.isChain hC.ne_nil).concat
      (toSimpleGraphInclusive_adj_of_adj hloop hC.adj_getLast_head)).IsCycle := by
  let w := walkOfRel (toSimpleGraphInclusive_adj_of_adj hloop) C hC.isChain hC.ne_nil
  have hw_len : w.length + 1 = C.length := by rw [← w.length_support, support_walkOfRel]
  have hnot : ¬ (w.concat (toSimpleGraphInclusive_adj_of_adj hloop hC.adj_getLast_head)).Nil :=
    fun h ↦ by have := SimpleGraph.Walk.length_eq_zero_iff.mpr h; simp at this
  rw [SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length, SimpleGraph.Walk.isPath_def,
    SimpleGraph.Walk.support_dropLast hnot, SimpleGraph.Walk.support_concat,
    support_walkOfRel, List.dropLast_concat, SimpleGraph.Walk.length_concat]
  dsimp only [w] at hw_len; exact ⟨hC.nodup, by omega⟩

private lemma isOriented_of_isUnicyclicDirected_three_le [Fintype V] {D : Digraph V} {C : List V}
    (hU : IsUnicyclicDirected D C) (h3 : 3 ≤ C.length) : D.IsOriented ∧
      ∀ [DecidableRel D.toSimpleGraphInclusive.Adj], D.toSimpleGraphInclusive.IsUnicyclic := by
  classical
  have hsum := card_edgeSet_inclusive_add_strict hU.isLoopless; rw [hU.arcCount_eq] at hsum
  have hconn_lb : Fintype.card V ≤ Nat.card D.toSimpleGraphInclusive.edgeSet + 1 := by
    simpa [Nat.card_eq_fintype_card] using hU.connected.card_vert_le_card_edgeSet_add_one
  have hG_ne : Nat.card D.toSimpleGraphInclusive.edgeSet + 1 ≠ Fintype.card V := fun heq ↦
    (SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨hU.connected, heq.trans Nat.card_eq_fintype_card.symm⟩).isAcyclic _
      (isCycle_walkOfChain_concat hU.isLoopless hU.isDirectedCycle h3)
  have hH0 : D.toSimpleGraphStrict.edgeFinset.card = 0 := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]; omega
  refine ⟨fun u v huv hvu ↦ notMem_empty s(u, v) (card_eq_zero.mp hH0 ▸
    SimpleGraph.mem_edgeFinset.mpr ⟨hU.isLoopless.ne_of_adj huv, huv, hvu⟩), fun {_} ↦
      ⟨hU.connected, by rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]; omega⟩⟩

/-- In `IsUnicyclicDirected` (`3 ≤ C.length`), `D.toSimpleGraphInclusive.IsUnicyclic`. -/
theorem IsUnicyclicDirected.isUnicyclic_of_three_le_length [Fintype V] {D : Digraph V}
    {C : List V} (hU : IsUnicyclicDirected D C) (h3 : 3 ≤ C.length) :
    ∀ [DecidableRel D.toSimpleGraphInclusive.Adj], D.toSimpleGraphInclusive.IsUnicyclic :=
  (isOriented_of_isUnicyclicDirected_three_le hU h3).2

/-- When `C.length = 2` in an `IsUnicyclicDirected` digraph, `D.toSimpleGraphInclusive` is a tree
and the single digon of `D` is supported on `C`. -/
theorem IsUnicyclicDirected.isTree_of_length_eq_two [Fintype V] {D : Digraph V} {C : List V}
    (hU : IsUnicyclicDirected D C) (h2 : C.length = 2) : D.toSimpleGraphInclusive.IsTree ∧
      ∀ ⦃x y : V⦄, D.Adj x y → D.Adj y x → x ∈ C ∧ y ∈ C := by
  classical
  rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> [simp at h2; simp at h2; skip; simp at h2]
  have hC := hU.isDirectedCycle
  have hmem_H : s(a, b) ∈ D.toSimpleGraphStrict.edgeFinset := SimpleGraph.mem_edgeFinset.mpr
    ⟨by simpa using (List.nodup_cons.mp hC.nodup).1,
      (List.isChain_cons_cons.mp hC.isChain).1, by simpa using hC.adj_getLast_head⟩
  have hsum := card_edgeSet_inclusive_add_strict hU.isLoopless
  have hconn_lb := hU.connected.card_vert_le_card_edgeSet_add_one
  simp only [hU.arcCount_eq, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    at hsum hconn_lb
  have hH_pos : 1 ≤ D.toSimpleGraphStrict.edgeFinset.card := card_pos.mpr ⟨s(a, b), hmem_H⟩
  have hH_eq : D.toSimpleGraphStrict.edgeFinset = {s(a, b)} := by
    obtain ⟨e, he⟩ := card_eq_one.mp (by omega : D.toSimpleGraphStrict.edgeFinset.card = 1)
    rw [he] at hmem_H; rw [he, mem_singleton.mp hmem_H]
  refine ⟨SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hU.connected, by
    simp only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]; omega⟩,
    fun x y hxy hyx ↦ ?_⟩
  have hm : s(x, y) ∈ D.toSimpleGraphStrict.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ⟨hU.isLoopless.ne_of_adj hxy, hxy, hyx⟩
  rw [hH_eq, mem_singleton, Sym2.eq_iff] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private def walkOfArrowWalk {D : Digraph V} {G : SimpleGraph V}
    (hle : ∀ ⦃x y : V⦄, D.Adj x y → G.Adj x y) :
    ∀ {u v : V}, TauCeti.ArrowWalk D.AdjHom u v → G.Walk u v
  | _, _, .nil _ => SimpleGraph.Walk.nil
  | _, _, .cons p e => (walkOfArrowWalk hle p).concat (hle e.down)

private lemma support_walkOfArrowWalk {D : Digraph V} {G : SimpleGraph V}
    (hle : ∀ ⦃x y : V⦄, D.Adj x y → G.Adj x y) :
    ∀ {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v), (walkOfArrowWalk hle p).support = p.vertices
  | _, _, .nil _ => by simp [walkOfArrowWalk]
  | _, _, .cons p e => by
    rw [walkOfArrowWalk, SimpleGraph.Walk.support_concat, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, support_walkOfArrowWalk hle p]

private lemma length_walkOfArrowWalk {D : Digraph V} {G : SimpleGraph V}
    (hle : ∀ ⦃x y : V⦄, D.Adj x y → G.Adj x y) :
    ∀ {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v), (walkOfArrowWalk hle p).length = p.length
  | _, _, .nil _ => by simp [walkOfArrowWalk]
  | _, _, .cons p _ => by simp [walkOfArrowWalk, length_walkOfArrowWalk hle p]

private lemma isAcyclic_of_isOriented_of_toSimpleGraphInclusive_isAcyclic {D : Digraph V}
    (hor : D.IsOriented) (hacyc : D.toSimpleGraphInclusive.IsAcyclic) : D.IsAcyclic := by
  let _ : Quiver V := ⟨D.AdjHom⟩; rw [Digraph.isAcyclic_iff_not_exists_isCycle]
  rintro ⟨v, c, hc⟩
  obtain ⟨hpos, hnd_tail⟩ := (TauCeti.ArrowWalk.isCycle_def c).mp hc
  let w := walkOfArrowWalk (toSimpleGraphInclusive_adj_of_adj hor.isLoopless) c
  have h3 : 3 ≤ w.length := by
    rw [length_walkOfArrowWalk]; cases c with
    | nil => simp at hpos
    | @cons _ _ q e1 => cases q with
      | nil => exact absurd e1.down (hor.isLoopless _)
      | @cons _ _ r e2 => cases r with
        | nil => exact absurd e1.down (hor e2.down)
        | @cons _ _ _ _ => simp [Quiver.Path.length_cons]
  have hnot : ¬ w.Nil := fun h ↦ by have := SimpleGraph.Walk.length_eq_zero_iff.mpr h; omega
  exact hacyc w (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by
    rw [SimpleGraph.Walk.isPath_def, w.support_tail_of_not_nil hnot, support_walkOfArrowWalk]
    exact hnd_tail, h3⟩)

private def cutDigraph (D : Digraph V) (C : List V) (hne : C ≠ []) : Digraph V :=
  ⟨fun x y ↦ D.Adj x y ∧ ¬ (x = C.getLast hne ∧ y = C.head hne)⟩

private lemma chain_of_delete_closing_arc {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) : C.IsChain (cutDigraph D C hC.ne_nil).Adj := by
  rw [List.isChain_iff_getElem]; intro i hi
  refine ⟨List.isChain_iff_getElem.mp hC.isChain i hi, fun ⟨hx, _⟩ ↦ ?_⟩
  have := Fin.mk.inj <| (List.nodup_iff_injective_getElem.mp hC.nodup)
    (a₁ := ⟨i, by omega⟩) (a₂ := ⟨C.length - 1, by omega⟩) (hx.trans (List.getLast_eq_getElem _))
  omega

private structure UnicyclicCutModel (V : Type*) (D : Digraph V) (C : List V) (hne : C ≠ []) where
  Grem : SimpleGraph V
  horRem : (cutDigraph D C hne).IsOriented
  hDrem_acyc : (cutDigraph D C hne).IsAcyclic
  hGrem_acyc : Grem.IsAcyclic
  hDG_rem : ∀ ⦃x y : V⦄, (cutDigraph D C hne).Adj x y → Grem.Adj x y
  pC : Grem.Path (C.head hne) (C.getLast hne)
  hpC_supp : pC.1.support = C

private lemma exists_unicyclicCutModel [Fintype V] {D : Digraph V} {C : List V}
    (hU : IsUnicyclicDirected D C) :
    Nonempty (UnicyclicCutModel V D C hU.isDirectedCycle.ne_nil) := by
  classical
  have hC := hU.isDirectedCycle; let u₀ := C.getLast hC.ne_nil; let v₀ := C.head hC.ne_nil
  let Drem := cutDigraph D C hC.ne_nil; have hC_ch := chain_of_delete_closing_arc hC
  by_cases h3 : 3 ≤ C.length
  · obtain ⟨hor, huni⟩ := isOriented_of_isUnicyclicDirected_three_le hU h3
    have horRem : Drem.IsOriented := hor.anti fun _ _ h ↦ h.1
    let G := D.toSimpleGraphInclusive; let Grem := G.deleteEdges {s(u₀, v₀)}
    have hnot_br : ¬ G.IsBridge s(u₀, v₀) := fun hbr ↦ hbr.notMem_edges_of_isCycle
      (isCycle_walkOfChain_concat hU.isLoopless hC h3)
      (by simp [SimpleGraph.Walk.edges_concat, u₀, v₀])
    have hGrem_card : Nat.card Grem.edgeSet + 1 = Nat.card V := by
      have hsub : Grem.edgeFinset = G.edgeFinset.erase s(u₀, v₀) := by
        ext e; induction e using Sym2.inductionOn with | _ x y =>
        simp only [Grem, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.deleteEdges_adj, mem_erase, Set.mem_singleton_iff, ne_eq]; tauto
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        hsub, card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr
          (toSimpleGraphInclusive_adj_of_adj hU.isLoopless hC.adj_getLast_head)), huni.2]
      have := Fintype.card_pos_iff.mpr hU.connected.nonempty; omega
    have hGrem_acyc : Grem.IsAcyclic := (SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨hU.connected.preconnected.connected_deleteEdges_of_not_isBridge hnot_br,
        hGrem_card⟩).isAcyclic
    have hDG_rem : ∀ ⦃x y : V⦄, Drem.Adj x y → Grem.Adj x y := fun x y ⟨hxy, hnot⟩ ↦
      SimpleGraph.deleteEdges_adj.mpr ⟨toSimpleGraphInclusive_adj_of_adj hU.isLoopless hxy,
        fun heq ↦ by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hnot ⟨rfl, rfl⟩, hor hC.adj_getLast_head hxy]⟩
    exact ⟨⟨Grem, horRem, isAcyclic_of_isOriented_of_toSimpleGraphInclusive_isAcyclic horRem
      (hGrem_acyc.anti fun _ _ ⟨_, h⟩ ↦ h.elim (hDG_rem ·) (hDG_rem · |>.symm)),
      hGrem_acyc, hDG_rem, ⟨walkOfRel hDG_rem C hC_ch hC.ne_nil, by
        rw [SimpleGraph.Walk.isPath_def, support_walkOfRel]; exact hC.nodup⟩,
      support_walkOfRel hDG_rem C hC_ch hC.ne_nil⟩⟩
  · have hlen2 : C.length = 2 := by have := hU.two_le_length; omega
    obtain ⟨htree, hdig⟩ := hU.isTree_of_length_eq_two hlen2
    rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;>
      [simp at hlen2; simp at hlen2; skip; simp at hlen2]
    have horRem : Drem.IsOriented := fun x y ⟨hxy, hnot⟩ ⟨hyx, hnot'⟩ ↦ by
      obtain ⟨hxC, hyC⟩ := hdig hxy hyx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxC hyC
      rcases hxC with rfl | rfl <;> rcases hyC with rfl | rfl
      exacts [hU.isLoopless.not_adj_self _ hxy, hnot' ⟨rfl, rfl⟩,
        hnot ⟨rfl, rfl⟩, hU.isLoopless.not_adj_self _ hxy]
    have hDrem_le : Drem.toSimpleGraphInclusive ≤ D.toSimpleGraphInclusive := fun _ _ ⟨hne, h⟩ ↦
      ⟨hne, h.elim (fun h1 ↦ .inl h1.1) fun h2 ↦ .inr h2.1⟩
    exact ⟨⟨D.toSimpleGraphInclusive, horRem,
      isAcyclic_of_isOriented_of_toSimpleGraphInclusive_isAcyclic horRem
        (htree.isAcyclic.anti hDrem_le), htree.isAcyclic,
      fun _ _ h ↦ toSimpleGraphInclusive_adj_of_adj hU.isLoopless h.1,
      SimpleGraph.Path.singleton (toSimpleGraphInclusive_adj_of_adj hU.isLoopless
        (List.isChain_cons_cons.mp hC.isChain).1), rfl⟩⟩

private lemma reflTransGen_or_split {D : Digraph V} {C : List V} (hne : C ≠ []) :
    ∀ {a b : V}, Relation.ReflTransGen D.Adj a b →
      Relation.ReflTransGen (cutDigraph D C hne).Adj a b ∨
        (Relation.ReflTransGen (cutDigraph D C hne).Adj a (C.getLast hne) ∧
          Relation.ReflTransGen (cutDigraph D C hne).Adj (C.head hne) b) := by
  classical
  intro a b hab; induction hab with
  | refl => exact .inl .refl
  | @tail y z _ hyz ih =>
    by_cases hcut : y = C.getLast hne ∧ z = C.head hne
    · rcases hcut with ⟨rfl, rfl⟩; rcases ih with hay | ⟨hau, _⟩ <;> exact .inr ⟨‹_›, .refl⟩
    · rcases ih with hay | ⟨hau, hvz⟩
      exacts [.inl (hay.tail ⟨hyz, hcut⟩), .inr ⟨hau, hvz.tail ⟨hyz, hcut⟩⟩]

private lemma mem_cycle_of_toSCC_eq_ne {D : Digraph V} {C : List V} {hne : C ≠ []}
    (M : UnicyclicCutModel V D C hne) {x y : V} (heq : D.toSCC x = D.toSCC y) (hne' : x ≠ y) :
    x ∈ C := by
  obtain ⟨hxy, hyx⟩ := D.toSCC_eq_iff.mp heq
  have hboth : Relation.ReflTransGen (cutDigraph D C hne).Adj (C.head hne) x ∧
      Relation.ReflTransGen (cutDigraph D C hne).Adj x (C.getLast hne) := by
    rcases reflTransGen_or_split hne hxy with hxy' | ⟨hxu, hv0y⟩ <;>
      rcases reflTransGen_or_split hne hyx with hyx' | ⟨hyu, hv0x⟩
    exacts [absurd (M.hDrem_acyc.eq_of_reflTransGen hxy' hyx') hne', ⟨hv0x, hxy'.trans hyu⟩,
      ⟨hv0y.trans hyx', hxu⟩, ⟨hv0x, hxu⟩]
  obtain ⟨⟨p₁⟩, ⟨p₂⟩⟩ := And.imp (cutDigraph D C hne).nonempty_arrowWalk_iff_reflTransGen.mpr
    (cutDigraph D C hne).nonempty_arrowWalk_iff_reflTransGen.mpr hboth
  let p := p₁.comp p₂; let w := walkOfArrowWalk M.hDG_rem p
  have hw_eq := (M.hGrem_acyc.subsingleton_path _ _).elim ⟨w, by
    rw [SimpleGraph.Walk.isPath_def, support_walkOfArrowWalk]
    exact (TauCeti.ArrowWalk.isPath_def p).mp (M.hDrem_acyc.isPath_arrowWalk p)⟩ M.pC
  rw [← (congrArg (fun q : M.Grem.Path _ _ ↦ q.1.support) hw_eq).trans M.hpC_supp,
    support_walkOfArrowWalk, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
  exact .inr (List.mem_of_mem_head? (@Quiver.Path.vertices_head? _ ⟨_⟩ _ _ p₂))

private lemma reflTransGen_of_isChain_getElem {D : Digraph V} {L : List V} (hch : L.IsChain D.Adj)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) :
    Relation.ReflTransGen D.Adj (L[i]'hi) (L[j]'hj) := by induction j with
  | zero => rcases Nat.le_zero.mp hij with rfl; exact .refl
  | succ k ih =>
    rcases hij.eq_or_lt with rfl | hlt
    exacts [.refl, (ih (by omega) (by omega)).tail (List.isChain_iff_getElem.mp hch k hj)]

/-- In `IsUnicyclicDirected`, the SCC containing `C.head` has carrier `{v | v ∈ C}`. -/
theorem IsUnicyclicDirected.scc_head_carrier [Fintype V] {D : Digraph V} {C : List V}
    (hU : IsUnicyclicDirected D C) :
    (D.toSCC (C.head hU.isDirectedCycle.ne_nil)).carrier = {v : V | v ∈ C} := by
  have hC := hU.isDirectedCycle; obtain ⟨M⟩ := exists_unicyclicCutModel hU
  ext v; rw [Digraph.SCC.mem_carrier, Set.mem_ofPred_eq]; refine ⟨fun heq ↦ ?_, fun hv ↦ ?_⟩
  · by_cases hv0 : v = C.head hC.ne_nil
    exacts [hv0 ▸ List.head_mem hC.ne_nil, mem_cycle_of_toSCC_eq_ne M heq hv0]
  · rw [D.toSCC_eq_iff]; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hpos := List.length_pos_of_ne_nil hC.ne_nil
    exact ⟨((List.getLast_eq_getElem hC.ne_nil).symm ▸ reflTransGen_of_isChain_getElem hC.isChain
      hi (Nat.sub_lt hpos Nat.zero_lt_one) (by omega)).tail hC.adj_getLast_head,
      (List.head_eq_getElem_zero hC.ne_nil).symm ▸
        reflTransGen_of_isChain_getElem hC.isChain hpos hi (Nat.zero_le _)⟩

/-- In `IsUnicyclicDirected`, every vertex outside `C` forms a singleton SCC. -/
theorem IsUnicyclicDirected.scc_carrier_eq_singleton_of_notMem [Fintype V] {D : Digraph V}
    {C : List V} (hU : IsUnicyclicDirected D C) {w : V} (hw : w ∉ C) :
    (D.toSCC w).carrier = {w} := by
  obtain ⟨M⟩ := exists_unicyclicCutModel hU; ext x
  simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
  exact ⟨fun heq ↦ by by_contra hne; exact hw (mem_cycle_of_toSCC_eq_ne M heq.symm (Ne.symm hne)),
    fun h ↦ h ▸ rfl⟩

private lemma adj_in_walk_of_isPath_of_isChain {D : Digraph V} {G : SimpleGraph V}
    (hor : D.IsOriented) (hacyc : G.IsAcyclic) (hle : ∀ ⦃x y : V⦄, D.Adj x y → G.Adj x y) :
    ∀ {a b : V} (w : G.Walk a b), w.IsPath → w.support.IsChain D.Adj →
      ∀ {x y : V}, x ∈ w.support → y ∈ w.support → D.Adj x y →
        ∃ i : ℕ, ∃ (hi : i + 1 < w.support.length), w.support[i] = x ∧ w.support[i + 1] = y
  | _, _, .nil, _, _, _, _, hx, hy, hxy => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx hy
    subst hx hy; exact absurd hxy (hor.isLoopless _)
  | a, _, .cons hadj tail, hw, hch, x, y, hx, hy, hxy => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx hy
    have hadj_a_snd : D.Adj a (SimpleGraph.Walk.cons hadj tail).snd := by
      cases tail <;> exact (List.isChain_cons_cons.mp hch).1
    rcases hx with rfl | hx_tail <;> rcases hy with rfl | hy_tail
    · exact absurd hxy (hor.isLoopless _)
    · have hy_snd := hacyc.eq_snd_of_adj_start hw (hle hxy) (by simp [hy_tail])
      refine ⟨0, by cases tail <;> simp, rfl, ?_⟩; cases tail <;> simpa using hy_snd.symm
    · have hx_snd := hacyc.eq_snd_of_adj_start hw (hle hxy).symm (by simp [hx_tail])
      exact absurd hadj_a_snd (hor (hx_snd ▸ hxy))
    · obtain ⟨i, hi, hix, hiy⟩ := adj_in_walk_of_isPath_of_isChain hor hacyc hle tail
        hw.of_cons (List.isChain_cons.mp hch).2 hx_tail hy_tail hxy
      exact ⟨i + 1, Nat.succ_lt_succ hi, hix, hiy⟩

/-- In `IsUnicyclicDirected`, `(D.induce {v | v ∈ C}).arcCount = C.length`. -/
theorem IsUnicyclicDirected.induce_cycle_arcCount [Fintype V] {D : Digraph V} {C : List V}
    [Fintype ({v : V | v ∈ C} : Set V)] (hU : IsUnicyclicDirected D C) :
    (D.induce {v : V | v ∈ C}).arcCount = C.length := by
  classical
  have hC := hU.isDirectedCycle; obtain ⟨M⟩ := exists_unicyclicCutModel hU
  let S : Set V := {v : V | v ∈ C}; have hinj := List.nodup_iff_injective_getElem.mp hC.nodup
  have hcard : Fintype.card S = C.length := by
    rw [← List.toFinset_card_of_nodup hC.nodup, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm)
  have hout (x : S) : (D.induce S).outDegree x = 1 := by
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp x.2; let j := (i + 1) % C.length
    let y₀ : S := ⟨C[j]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hC.ne_nil)),
      List.getElem_mem _⟩
    have hadj_y₀ : (D.induce S).Adj x y₀ := by
      rw [Digraph.induce_adj, ← hxi]; by_cases hlt : i + 1 < C.length
      · simpa [y₀, j, Nat.mod_eq_of_lt hlt] using List.isChain_iff_getElem.mp hC.isChain i hlt
      · have hadj := hC.adj_getLast_head; rw [List.getLast_eq_getElem,
          List.head_eq_getElem_zero] at hadj; simpa [y₀, j, show i + 1 = C.length by omega,
          show C.length - 1 = i by omega] using hadj
    have huniq (y : S) (hxy : (D.induce S).Adj x y) : y = y₀ := by
      rw [Digraph.induce_adj] at hxy; apply Subtype.ext
      by_cases hcut : x.1 = C.getLast hC.ne_nil ∧ y.1 = C.head hC.ne_nil
      · have hx_last : i = C.length - 1 := Fin.mk.inj <| hinj (a₁ := ⟨i, hi⟩)
          (a₂ := ⟨C.length - 1, by omega⟩) (hxi.trans (hcut.1.trans (List.getLast_eq_getElem _)))
        rw [hcut.2, List.head_eq_getElem_zero]; simp [y₀, j, show i + 1 = C.length by omega]
      · obtain ⟨k, hk, hkx, hky⟩ := adj_in_walk_of_isPath_of_isChain M.horRem M.hGrem_acyc
          M.hDG_rem M.pC.1 M.pC.2 (M.hpC_supp.symm ▸ chain_of_delete_closing_arc hC)
          (by rw [M.hpC_supp]; exact x.2) (by rw [M.hpC_supp]; exact y.2) ⟨hxy, hcut⟩
        have hk' : k + 1 < C.length := M.hpC_supp ▸ hk
        have hki : k = i := Fin.mk.inj <| hinj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨i, hi⟩)
          (((List.getElem_of_eq M.hpC_supp _).symm.trans hkx).trans hxi.symm)
        subst hki; simp only [y₀, j, Nat.mod_eq_of_lt hk']
        exact ((List.getElem_of_eq M.hpC_supp _).symm.trans hky).symm
    rw [Digraph.outDegree_eq_card_filter, show (univ.filter fun y : S ↦ (D.induce S).Adj x y) =
        {y₀} from Finset.ext fun y ↦ by
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨huniq y, fun h ↦ h ▸ hadj_y₀⟩, card_singleton]
  simpa [hout, hcard] using (Digraph.sum_outDegree_eq_arcCount (D.induce S)).symm

end UnicyclicDefinitionAndStructure

section UnicyclicSpectra

variable {V : Type*}

private noncomputable def induceTGain (Φ : TGainDigraph V) (S : Set V) : TGainDigraph S where
  digraph := Φ.digraph.induce S
  loopless v hv := Φ.loopless v.1 (Digraph.induce_adj.mp hv)
  gain u v := Φ.gain u.1 v.1
  gain_of_not_adj _ _ h := Φ.gain_of_not_adj (mt Digraph.induce_adj.mpr h)

private lemma listGain_map_subtype {φ : V → V → Circle} (S : Set V) :
    ∀ L : List S, listGain (fun u v : S ↦ φ u.1 v.1) L = listGain φ (L.map Subtype.val)
  | [] => rfl | [_] => rfl
  | _ :: b :: t => by rw [listGain_cons_cons, listGain_map_subtype S (b :: t)]; simp

private lemma cycleGain_induceTGain (Φ : TGainDigraph V) {C : List V} (S : Set V)
    (hCS : ∀ v ∈ C, v ∈ S) :
    cycleGain (induceTGain Φ S) (C.attachWith (· ∈ S) hCS) = cycleGain Φ C := by
  cases C with | nil => rfl | cons a rest =>
  let aS : S := ⟨a, hCS a List.mem_cons_self⟩
  let Csub := aS :: rest.attachWith (· ∈ S) fun _ h ↦ hCS _ (List.mem_cons_of_mem a h)
  change cycleGain (induceTGain Φ S) Csub = cycleGain Φ (a :: rest)
  dsimp only [Csub, induceTGain]; rw [cycleGain_cons, cycleGain_cons, listGain_map_subtype,
    show (Csub ++ [aS]).map Subtype.val = a :: (rest ++ [a]) by simp [Csub, aS]]; rfl

/-- **Theorem 4.4 (charpoly)**: a $\mathbb{T}$-gain unicyclic digraph on $n$ vertices with $C$ of
length $\ell$ has charpoly $\lambda^{n - \ell}(\lambda^\ell - \varphi(C))$. -/
theorem unicyclic_charpoly [Fintype V] [DecidableEq V] {Φ : TGainDigraph V} {C : List V}
    (hU : IsUnicyclicDirected Φ.digraph C) :
    (gainAdjMatrix Φ).charpoly = Polynomial.X ^ (Fintype.card V - C.length) *
      (Polynomial.X ^ C.length - Polynomial.C (cycleGain Φ C : ℂ)) := by
  classical
  let D := Φ.digraph; let hC := hU.isDirectedCycle; let c₀ := D.toSCC (C.head hC.ne_nil)
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  obtain ⟨e, _, _, hle⟩ := D.exists_scc_equiv_fin_anti_fintype
  let b : V → (Fin (Fintype.card D.SCC))ᵒᵈ := fun v ↦ OrderDual.toDual (e (D.toSCC v))
  let φ : D.SCC ≃ (Fin (Fintype.card D.SCC))ᵒᵈ := e.trans OrderDual.toDual
  have hBT : (gainAdjMatrix Φ).BlockTriangular b := fun i j hij ↦
    gainAdjMatrix_apply_of_not_adj fun hadj ↦
      (not_le_of_gt (OrderDual.toDual_lt_toDual.mp hij)) (hle (D.toSCC_le_of_adj hadj))
  rw [hBT.charpoly, eq_univ_iff_forall.mpr fun a ↦
    let ⟨v, hv⟩ := D.toSCC_surjective (e.symm (OrderDual.ofDual a))
    mem_image.mpr ⟨v, mem_univ v, by simp [b, hv]⟩, ← Equiv.prod_comp φ]
  have hc_other (c : D.SCC) (hne : c ≠ c₀) : ∃ w ∉ C, c.carrier = {w} :=
    let ⟨w, hw⟩ := c.carrier_nonempty
    have hwn : w ∉ C := fun hm ↦ hne <| (Digraph.SCC.mem_carrier.mp hw).symm.trans
      (Digraph.SCC.mem_carrier.mp (hU.scc_head_carrier ▸ hm))
    ⟨w, hwn, (Digraph.SCC.mem_carrier.mp hw).symm ▸ hU.scc_carrier_eq_singleton_of_notMem hwn⟩
  have hc₀_blk : ((gainAdjMatrix Φ).toSquareBlock b (φ c₀)).charpoly =
      X ^ C.length - Polynomial.C (cycleGain Φ C : ℂ) := by
    let S : Set V := {v | v ∈ C}; let Csub : List S := C.attachWith (· ∈ S) fun _ h ↦ h
    let σ : {v : V // b v = φ c₀} ≃ S := Equiv.subtypeEquivRight fun v ↦ by
      simp [φ, b, c₀, S, D, ← hU.scc_head_carrier, Digraph.SCC.mem_carrier]
    rw [← Matrix.charpoly_reindex σ _, show Matrix.reindex σ σ
        ((gainAdjMatrix Φ).toSquareBlock b (φ c₀)) = gainAdjMatrix (induceTGain Φ S) from by
      ext u v; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
        Matrix.of_apply, gainAdjMatrix_apply, induceTGain, Digraph.induce_adj]; rfl]
    have hCsub : (induceTGain Φ S).digraph.IsDirectedCycle Csub :=
      ⟨fun hn ↦ hC.ne_nil (by simpa [Csub] using congrArg List.length hn),
        List.Nodup.of_map Subtype.val (by simpa [Csub] using hC.nodup),
        List.isChain_iff_getElem.mpr fun i hi ↦ by
          simp only [Csub, induceTGain, Digraph.induce_adj, List.length_attachWith] at hi ⊢
          simpa [List.getElem_attachWith] using List.isChain_iff_getElem.mp hC.isChain i hi,
        by have hadj := hC.adj_getLast_head
           rw [List.head_eq_getElem_zero, List.getLast_eq_getElem] at hadj
           simp only [induceTGain, Digraph.induce_adj]
           rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; simpa [Csub] using hadj⟩
    have hlen_sub : Csub.length = Fintype.card S := by
      rw [List.length_attachWith, ← List.toFinset_card_of_nodup hC.nodup, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset)
    rw [directedCycle_charpoly hCsub hlen_sub
        (by rw [← hlen_sub, List.length_attachWith]; exact hU.induce_cycle_arcCount),
      ← hlen_sub, List.length_attachWith, cycleGain_induceTGain Φ S]
  have hother_blk : ∀ c ∈ univ.erase c₀,
      ((gainAdjMatrix Φ).toSquareBlock b (φ c)).charpoly = X := fun c hc ↦ by
    obtain ⟨w, _, hcar⟩ := hc_other c (mem_erase.mp hc).1
    have hx (x : {v : V // b v = φ c}) : x.1 = w := Set.mem_singleton_iff.mp
      (hcar ▸ (by simpa [b, φ, Digraph.SCC.mem_carrier] using x.2 : x.1 ∈ c.carrier))
    let _ : Unique {v : V // b v = φ c} := ⟨⟨⟨w, by simp [b, φ, Digraph.SCC.mem_carrier.mp
      (hcar ▸ Set.mem_singleton w)]⟩⟩, fun x ↦ Subtype.ext (hx x)⟩
    rw [show (gainAdjMatrix Φ).toSquareBlock b (φ c) = 0 from by
        ext u v; simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.zero_apply,
          (hx u).trans (hx v).symm, gainAdjMatrix_diag],
      Matrix.charpoly_zero, Fintype.card_unique, pow_one]
  have hscc_card : Fintype.card D.SCC - 1 = Fintype.card V - C.length := by
    have hsum := Digraph.SCC.sum_card_finset (D := D)
    have hc₀_fin : c₀.finset = C.toFinset := coe_inj.mp <| by
      rw [Digraph.SCC.coe_finset, hU.scc_head_carrier]; ext v; simp
    have hother_fin (c : D.SCC) (hc : c ∈ univ.erase c₀) : c.finset.card = 1 := by
      obtain ⟨w, _, hcar⟩ := hc_other c (mem_erase.mp hc).1
      rw [coe_inj.mp (show (c.finset : Set V) = ({w} : Finset V) by
        rw [Digraph.SCC.coe_finset, hcar]; simp), card_singleton]
    rw [← add_sum_erase univ _ (mem_univ c₀), hc₀_fin, List.toFinset_card_of_nodup hC.nodup,
      sum_congr rfl hother_fin, sum_const, card_erase_of_mem (mem_univ c₀), card_univ,
      smul_eq_mul, mul_one] at hsum; omega
  rw [← mul_prod_erase univ _ (mem_univ c₀), hc₀_blk, prod_congr rfl hother_blk, prod_const,
    card_erase_of_mem (mem_univ c₀), card_univ, hscc_card, mul_comm]

/-- **Theorem 4.4 (spectrum)**: `{0}` (if `C.length < |V|`) union `C.length`-th roots of `g`. -/
theorem unicyclic_spectrum [Fintype V] [DecidableEq V] {Φ : TGainDigraph V} {C : List V}
    (hU : IsUnicyclicDirected Φ.digraph C) :
    spectrum ℂ (gainAdjMatrix Φ) = (if C.length < Fintype.card V then ({0} : Set ℂ) else ∅) ∪
      {z : ℂ | z ^ C.length = (cycleGain Φ C : ℂ)} := by
  have hle := hU.length_le_card; ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, unicyclic_charpoly hU]
  simp only [IsRoot, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero,
    pow_eq_zero_iff', sub_eq_zero, Set.mem_union, Set.mem_ofPred_eq]
  split_ifs with hlt <;> [simp [show Fintype.card V - C.length ≠ 0 by omega];
    simp [show Fintype.card V - C.length = 0 by omega]]

private lemma unicyclic_charpoly_prod_ne_zero [Fintype V] (C : List V) (h2 : 2 ≤ C.length)
    (g : Circle) : X ^ (Fintype.card V - C.length) * (X ^ C.length - Polynomial.C (g : ℂ)) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ X_ne_zero) fun h0 ↦ by
    have := congrArg natDegree h0; rw [natDegree_X_pow_sub_C, natDegree_zero] at this; omega

/-- **Theorem 4.4 (zero multiplicity)**: `0` has algebraic multiplicity `|V| - C.length`. -/
theorem unicyclic_charpoly_rootMultiplicity_zero [Fintype V] [DecidableEq V]
    {Φ : TGainDigraph V} {C : List V} (hU : IsUnicyclicDirected Φ.digraph C) :
    (gainAdjMatrix Φ).charpoly.rootMultiplicity 0 = Fintype.card V - C.length := by
  have h2 := hU.two_le_length
  have h0 : (X ^ C.length - Polynomial.C (cycleGain Φ C : ℂ)).rootMultiplicity 0 = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot, zero_pow (by omega : C.length ≠ 0),
      (cycleGain Φ C).coe_ne_zero])
  rw [unicyclic_charpoly hU, rootMultiplicity_mul (unicyclic_charpoly_prod_ne_zero C h2 _), h0,
    add_zero]; simpa using rootMultiplicity_X_sub_C_pow (0 : ℂ) (Fintype.card V - C.length)

/-- Multiset root-count of `0` in Theorem 4.4. -/
theorem unicyclic_charpoly_roots_count_zero [Fintype V] [DecidableEq V] {Φ : TGainDigraph V}
    {C : List V} (hU : IsUnicyclicDirected Φ.digraph C) :
    (gainAdjMatrix Φ).charpoly.roots.count 0 = Fintype.card V - C.length :=
  (count_roots _).trans (unicyclic_charpoly_rootMultiplicity_zero hU)

/-- **Theorem 4.4**: every root `z` of `z ^ C.length = g` has algebraic multiplicity `1`. -/
theorem unicyclic_charpoly_rootMultiplicity_of_pow_eq [Fintype V] [DecidableEq V]
    {Φ : TGainDigraph V} {C : List V} (hU : IsUnicyclicDirected Φ.digraph C) {z : ℂ}
    (hz : z ^ C.length = (cycleGain Φ C : ℂ)) :
    (gainAdjMatrix Φ).charpoly.rootMultiplicity z = 1 := by
  have h2 := hU.two_le_length
  have hz0 : z ≠ 0 := fun h ↦
    (cycleGain Φ C).coe_ne_zero (by rw [← hz, h, zero_pow (by omega : C.length ≠ 0)])
  rw [unicyclic_charpoly hU, rootMultiplicity_mul (unicyclic_charpoly_prod_ne_zero C h2 _),
    rootMultiplicity_eq_zero (by simp [IsRoot, pow_eq_zero_iff', hz0]), zero_add,
    rootMultiplicity_X_pow_sub_circle h2 _ hz]

/-- Multiset root-count form of `unicyclic_charpoly_rootMultiplicity_of_pow_eq`. -/
theorem unicyclic_charpoly_roots_count_of_pow_eq [Fintype V] [DecidableEq V]
    {Φ : TGainDigraph V} {C : List V} (hU : IsUnicyclicDirected Φ.digraph C) {z : ℂ}
    (hz : z ^ C.length = (cycleGain Φ C : ℂ)) : (gainAdjMatrix Φ).charpoly.roots.count z = 1 :=
  (count_roots _).trans (unicyclic_charpoly_rootMultiplicity_of_pow_eq hU hz)

/-- **Theorem 4.4**: every $\mathbb{T}$-gain unicyclic digraph has spectral radius `1`. -/
theorem unicyclic_specRadius [Fintype V] {Φ : TGainDigraph V} {C : List V}
    (hU : IsUnicyclicDirected Φ.digraph C) : specRadius (gainAdjMatrix Φ) = 1 := by
  classical
  have h2 := hU.two_le_length; have hspec := unicyclic_spectrum hU
  obtain ⟨z₀, hz₀⟩ := exists_pow_eq_circle (by omega : 0 < C.length) (cycleGain Φ C)
  refine specRadius_eq_one_of_spectrum_subset ⟨z₀, hspec ▸ Or.inr hz₀,
    norm_eq_one_of_pow_eq_circle (by omega) hz₀⟩ fun z hz ↦ ?_
  rcases hspec ▸ hz with hz0 | hz_pow
  · split_ifs at hz0 <;> simp_all
  · exact (norm_eq_one_of_pow_eq_circle (by omega) hz_pow).le

/-- **Corollary 4.5 (`cor:unicyclic-cospectral`)**: two unicyclic $\mathbb{T}$-gain digraphs are
cospectral iff they share vertex count, directed cycle length, and total cycle gain. -/
theorem unicyclic_cospectral_iff {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {Φ₁ : TGainDigraph V₁} {Φ₂ : TGainDigraph V₂} {C₁ : List V₁} {C₂ : List V₂}
    (hU₁ : IsUnicyclicDirected Φ₁.digraph C₁) (hU₂ : IsUnicyclicDirected Φ₂.digraph C₂) :
    AreCospectralHet (gainAdjMatrix Φ₁) (gainAdjMatrix Φ₂) ↔
      Fintype.card V₁ = Fintype.card V₂ ∧ C₁.length = C₂.length ∧
        cycleGain Φ₁ C₁ = cycleGain Φ₂ C₂ := by
  refine ⟨fun hcos ↦ ?_, fun ⟨hcard, hclen, hg⟩ ↦ by
    rw [areCospectralHet_iff, unicyclic_charpoly hU₁, unicyclic_charpoly hU₂, hcard, hclen, hg]⟩
  rw [areCospectralHet_iff] at hcos; have hcard : Fintype.card V₁ = Fintype.card V₂ :=
    (Matrix.charpoly_natDegree_eq_dim _).symm.trans
      ((congrArg natDegree hcos).trans (Matrix.charpoly_natDegree_eq_dim _))
  have hclen : C₁.length = C₂.length := by
    have hzero : Fintype.card V₁ - C₁.length = Fintype.card V₂ - C₂.length :=
      (unicyclic_charpoly_rootMultiplicity_zero hU₁).symm.trans ((congrArg (rootMultiplicity 0)
        hcos).trans (unicyclic_charpoly_rootMultiplicity_zero hU₂))
    have := hU₁.length_le_card; have := hU₂.length_le_card; omega
  rw [unicyclic_charpoly hU₁, unicyclic_charpoly hU₂, hcard, hclen] at hcos
  have h2 := hU₂.two_le_length; refine ⟨hcard, hclen, Circle.ext ?_⟩
  simpa [coeff_X_pow_mul', show 0 ≠ C₂.length by omega] using
    congrArg (fun p : ℂ[X] ↦ -(p.coeff (Fintype.card V₂ - C₂.length))) hcos

end UnicyclicSpectra

end Papers.arxiv_2608_23655
