module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjul Bhargava, "The existence and
   uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic
   squares, cubes, and hypercubes", arXiv:2609.26762 (v2), https://arxiv.org/abs/2609.26762.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26762.Defs
public import PaperLib.Combinatorics.SimpleGraph.HypercubeAut
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Automorphism Groups and Graph Embeddings for Hypercubes and Folded Hypercubes

Formalizes (`arXiv:2609.26762v2`, proved under standard Lean axioms) the algebraic description of
the folded hypercube graph $FQ_n$, the automorphism groups $\mathrm{Aut}(Q_n) \cong W(B_n)$,
$\mathrm{Aut}(FQ_n) \cong C_2^n \rtimes S_{n+1}$ (even $n$), and
$\mathrm{Aut}(H_j FQ_n) \cong (C_2^{n-1} \rtimes S_n) \times C_2 \cong W(B_n)$ (odd $n$),
as well as the classification of graph embeddings $Q_n \hookrightarrow FQ_n$ (even $n$) and
$Q_n \hookrightarrow H_j FQ_n$ (odd $n$).
-/

public section

namespace Papers.arxiv_2609_26762

open scoped BigOperators SimpleGraph Papers.arxiv_2609_26762

/-! ### Section 1: Algebraic description of $FQ_n$ -/

/-- The canonical bijection between `Bool` and `ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

@[simp] theorem boolEquivZMod2_false : boolEquivZMod2 false = 0 := by rfl
@[simp] theorem boolEquivZMod2_true : boolEquivZMod2 true = 1 := by rfl
@[simp] theorem boolEquivZMod2_symm_zero : boolEquivZMod2.symm 0 = false := by rfl
@[simp] theorem boolEquivZMod2_symm_one : boolEquivZMod2.symm 1 = true := by rfl

theorem boolEquivZMod2_not (b : Bool) : boolEquivZMod2 (!b) = boolEquivZMod2 b + 1 := by
  cases b <;> decide
theorem boolEquivZMod2_xor (a b : Bool) :
    boolEquivZMod2 (xor a b) = boolEquivZMod2 a + boolEquivZMod2 b := by
  cases a <;> cases b <;> decide
theorem boolEquivZMod2_symm_add (a b : ZMod 2) :
    boolEquivZMod2.symm (a + b) = xor (boolEquivZMod2.symm a) (boolEquivZMod2.symm b) := by
  fin_cases a <;> fin_cases b <;> rfl
theorem boolEquivZMod2_symm_add_one (a : ZMod 2) :
    boolEquivZMod2.symm (a + 1) = !boolEquivZMod2.symm a := by fin_cases a <;> rfl

private theorem liftZMod2_zero_vec {n : ℕ} : liftZMod2 (0 : Fin n → ZMod 2) = 0 :=
  funext fun k ↦ Fin.cases (by simp) (fun _ ↦ by simp) k

private theorem pi_single_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (k r : Fin (n + 1)) :
    Pi.single (M := fun _ ↦ ZMod 2) (σ k) 1 r = Pi.single (M := fun _ ↦ ZMod 2) k 1 (σ.symm r) := by
  by_cases h : r = σ k
  · subst h; simp
  · have h' : σ.symm r ≠ k := fun heq ↦ h (by simpa using congrArg σ heq)
    simp [h, h']

/-- The diagonal line $\langle (1, \dots, 1) \rangle \subseteq \mathbb{F}_2^{n+1}$. -/
def diagSubmoduleF2 (n : ℕ) : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2) :=
  Submodule.span (ZMod 2) {fun _ ↦ (1 : ZMod 2)}

/-- The quotient vector space $\mathbb{F}_2^{n+1} / \langle (1, \dots, 1) \rangle$. -/
abbrev QuotF2 (n : ℕ) : Type := (Fin (n + 1) → ZMod 2) ⧸ diagSubmoduleF2 n

theorem mem_diagSubmoduleF2_iff {n : ℕ} {v : Fin (n + 1) → ZMod 2} :
    v ∈ diagSubmoduleF2 n ↔ ∃ c : ZMod 2, v = fun _ ↦ c := by
  rw [diagSubmoduleF2, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm ▸ funext fun _ ↦ by simp⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, hc.symm ▸ funext fun _ ↦ by simp⟩⟩

private theorem quotF2_mk_eq_iff {n : ℕ} {v w : Fin (n + 1) → ZMod 2} :
    (Submodule.Quotient.mk v : QuotF2 n) = Submodule.Quotient.mk w ↔
      ∃ c : ZMod 2, ∀ k, v k - w k = c := by
  rw [Submodule.Quotient.eq, mem_diagSubmoduleF2_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun k ↦ congrFun hc k⟩, fun ⟨c, hc⟩ ↦ ⟨c, funext hc⟩⟩

private theorem quotF2_neg_eq_self {n : ℕ} (x : QuotF2 n) : -x = x := by
  have h : (-1 : ZMod 2) = 1 := by decide
  rw [← neg_one_smul (ZMod 2) x, h, one_smul]

/-- The algebraic folded hypercube graph on $\mathbb{F}_2^{n+1} / \langle \mathbf{1} \rangle$,
where `[v]` and `[w]` are adjacent iff `[v] ≠ [w]` and `[v] - [w] = [e_k]` for some `k`. -/
def foldedHypercubeQuotGraph (n : ℕ) : SimpleGraph (QuotF2 n) where
  Adj x y := x ≠ y ∧ ∃ k : Fin (n + 1), x - y = Submodule.Quotient.mk (Pi.single k (1 : ZMod 2))
  symm := ⟨fun x y ⟨hne, k, hk⟩ ↦
    ⟨hne.symm, k, by rw [← quotF2_neg_eq_self (y - x), neg_sub]; exact hk⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem foldedHypercubeQuotGraph_adj {n : ℕ} {x y : QuotF2 n} :
    (foldedHypercubeQuotGraph n).Adj x y ↔
      x ≠ y ∧ ∃ k : Fin (n + 1), x - y = Submodule.Quotient.mk (Pi.single k (1 : ZMod 2)) := by
  rfl

/-- Canonical bijection between hypercube vertices `Fin n → Bool` and `QuotF2 n`. -/
def vertexEquivQuotF2 (n : ℕ) : (Fin n → Bool) ≃ QuotF2 n where
  toFun x := Submodule.Quotient.mk (liftZMod2 fun i ↦ boolEquivZMod2 (x i))
  invFun q := Quotient.liftOn' q (fun v i ↦ boolEquivZMod2.symm (v i.succ - v 0)) (fun v w h ↦ by
    rcases mem_diagSubmoduleF2_iff.mp (by simpa [Submodule.quotientRel_def] using h) with ⟨c, hc⟩
    funext i; congr 1
    have h0 : v 0 - w 0 = c := congrFun hc 0
    have hi : v i.succ - w i.succ = c := congrFun hc i.succ
    linear_combination hi - h0)
  left_inv x := funext fun i ↦ by
    change boolEquivZMod2.symm (liftZMod2 (fun j ↦ boolEquivZMod2 (x j)) i.succ -
      liftZMod2 (fun j ↦ boolEquivZMod2 (x j)) 0) = x i; simp
  right_inv q := Quotient.inductionOn' q fun v ↦ by
    change (Submodule.Quotient.mk (liftZMod2 fun i ↦ boolEquivZMod2
      (boolEquivZMod2.symm (v i.succ - v 0))) : QuotF2 n) = Submodule.Quotient.mk v
    rw [quotF2_mk_eq_iff]; exact ⟨-v 0, fun k ↦ Fin.cases (by simp) (fun i ↦ by simp) k⟩

@[simp] theorem vertexEquivQuotF2_apply (n : ℕ) (x : Fin n → Bool) :
    vertexEquivQuotF2 n x = Submodule.Quotient.mk (liftZMod2 fun i ↦ boolEquivZMod2 (x i)) := by
  rfl

/-- Graph isomorphism between `foldedHypercubeGraph n` and `foldedHypercubeQuotGraph n`. -/
def foldedHypercubeGraph_iso_quot (n : ℕ) :
    foldedHypercubeGraph n ≃g foldedHypercubeQuotGraph n where
  toEquiv := vertexEquivQuotF2 n
  map_rel_iff' := by
    intro x y
    rw [foldedHypercubeQuotGraph_adj, foldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit,
      (vertexEquivQuotF2 n).injective.ne_iff]
    constructor
    · rintro ⟨hne, k, hk⟩
      change (Submodule.Quotient.mk ((liftZMod2 fun i ↦ boolEquivZMod2 (x i)) -
        (liftZMod2 fun i ↦ boolEquivZMod2 (y i))) : QuotF2 n) =
        Submodule.Quotient.mk (Pi.single k 1) at hk
      rw [quotF2_mk_eq_iff] at hk; rcases hk with ⟨c, hc⟩
      refine Fin.cases (fun hc' ↦ ?_) (fun j hc' ↦ ?_) k hc
      · have hc0 : c = 1 := by
          have h0 := hc' 0; simp only [Pi.sub_apply, liftZMod2_zero, Pi.single_eq_same] at h0
          exact (show (0 : ZMod 2) - 0 - 1 = 1 by decide).symm.trans h0 |>.symm
        refine Or.inr ⟨hne, funext fun i ↦ boolEquivZMod2.injective ?_⟩
        have hi := hc' i.succ
        simp only [Pi.sub_apply, liftZMod2_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero i),
          sub_zero, hc0] at hi
        rw [antipode_apply, boolEquivZMod2_not]
        exact (show ∀ a b : ZMod 2, a - b = 1 → b = a + 1 by decide) _ _ hi
      · have hc0 : c = 0 := by
          have h0 := hc' 0
          simp only [Pi.sub_apply, liftZMod2_zero,
            Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm] at h0
          simpa using h0.symm
        refine Or.inl ⟨j, funext fun i ↦ boolEquivZMod2.injective ?_⟩
        have hi := hc' i.succ; simp only [Pi.sub_apply, liftZMod2_succ, hc0] at hi
        by_cases hij : i = j
        · subst hij; simp only [Pi.single_eq_same, flipBit_apply_same, boolEquivZMod2_not] at hi ⊢
          exact (show ∀ a b : ZMod 2, a - b - 1 = 0 → b = a + 1 by decide) _ _ hi
        · have hne' : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
          simp only [Pi.single_eq_of_ne hne', sub_zero, flipBit_apply_ne hij] at hi ⊢
          exact (sub_eq_zero.mp hi).symm
    · rintro (⟨j, rfl⟩ | ⟨hne, rfl⟩)
      · refine ⟨(flipBit_ne_self j x).symm, j.succ, ?_⟩
        change (Submodule.Quotient.mk ((liftZMod2 fun i ↦ boolEquivZMod2 (x i)) -
          (liftZMod2 fun i ↦ boolEquivZMod2 (flipBit j x i))) : QuotF2 n) =
          Submodule.Quotient.mk (Pi.single j.succ 1)
        rw [quotF2_mk_eq_iff]; refine ⟨0, fun k ↦ Fin.cases (by simp) (fun i ↦ ?_) k⟩
        by_cases hij : i = j
        · subst hij; simp only [Pi.sub_apply, liftZMod2_succ, flipBit_apply_same,
            boolEquivZMod2_not, Pi.single_eq_same]
          exact (show ∀ a : ZMod 2, a - (a + 1) - 1 = 0 by decide) _
        · simp [hij, show i.succ ≠ j.succ from fun h ↦ hij (Fin.succ_injective _ h)]
      · refine ⟨hne, 0, ?_⟩
        change (Submodule.Quotient.mk ((liftZMod2 fun i ↦ boolEquivZMod2 (x i)) -
          (liftZMod2 fun i ↦ boolEquivZMod2 (antipode x i))) : QuotF2 n) =
          Submodule.Quotient.mk (Pi.single 0 1)
        rw [quotF2_mk_eq_iff]; refine ⟨1, fun k ↦ Fin.cases (by simp) (fun i ↦ ?_) k⟩
        simp only [Pi.sub_apply, liftZMod2_succ, antipode_apply, boolEquivZMod2_not,
          Pi.single_eq_of_ne (Fin.succ_ne_zero i), sub_zero]
        exact (show ∀ a : ZMod 2, a - (a + 1) = 1 by decide) _

/-! ### Section 2: Automorphism group of $Q_n$ -/

/-- Multiplicative isomorphism $\mathrm{Aut}(Q_n) \cong W(B_n)$ with the hyperoctahedral group. -/
noncomputable def hypercubeAutEquivHyperoctahedral (n : ℕ) :
    (SimpleGraph.hypercubeGraph n ≃g SimpleGraph.hypercubeGraph n) ≃* Hyperoctahedral n :=
  (SimpleGraph.hypercubeAutMulEquivSignedPerm n).trans (hyperoctahedralEquivSignedPerm n).symm

/-- Canonical homomorphism $W(B_n) \to \mathrm{Aut}(Q_n)$. -/
noncomputable def hyperoctahedralToHypercubeAut (n : ℕ) :
    Hyperoctahedral n →* (SimpleGraph.hypercubeGraph n ≃g SimpleGraph.hypercubeGraph n) :=
  (hypercubeAutEquivHyperoctahedral n).symm.toMonoidHom

theorem card_hypercubeAut (n : ℕ) :
    Fintype.card (SimpleGraph.hypercubeGraph n ≃g SimpleGraph.hypercubeGraph n) =
      2 ^ n * n.factorial :=
  SimpleGraph.card_hypercubeGraph_iso n

/-! ### Section 3: Automorphism group of $FQ_n$ and embeddings $Q_n \hookrightarrow FQ_n$ -/

/-- Canonical `Fintype` instance on automorphisms of `foldedHypercubeGraph n`. -/
noncomputable scoped instance instFintypeFoldedHypercubeAut (n : ℕ) :
    Fintype (foldedHypercubeGraph n ≃g foldedHypercubeGraph n) :=
  have : Finite (foldedHypercubeGraph n ≃g foldedHypercubeGraph n) :=
    Finite.of_injective (fun e ↦ (e : (Fin n → Bool) → (Fin n → Bool))) DFunLike.coe_injective
  Fintype.ofFinite _

/-- Canonical `Fintype` instance on graph embeddings $Q_n \hookrightarrow FQ_n$. -/
noncomputable scoped instance instFintypeFoldedGraphEmbedding (n : ℕ) :
    Fintype (GraphEmbedding (SimpleGraph.hypercubeGraph n) (foldedHypercubeGraph n)) :=
  Fintype.ofFinite _

private def graphAutCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : (G ≃g G) ≃* (H ≃g H) where
  toFun φ := e.symm.trans (φ.trans e)
  invFun ψ := e.trans (ψ.trans e.symm)
  left_inv φ := RelIso.ext fun x ↦ by simp
  right_inv ψ := RelIso.ext fun y ↦ by simp
  map_mul' φ ψ := RelIso.ext fun y ↦ by
    change e ((φ * ψ) (e.symm y)) = e (φ (e.symm (e (ψ (e.symm y)))))
    simp [RelIso.mul_apply]

private def foldedActFun {n : ℕ} (g : FoldedAutGroup n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ boolEquivZMod2.symm
    (Multiplicative.toAdd g.left i + permActZMod2 g.right (fun j ↦ boolEquivZMod2 (x j)) i)

private theorem foldedActFun_one {n : ℕ} (x : Fin n → Bool) :
    foldedActFun (1 : FoldedAutGroup n) x = x := funext fun i ↦ by
  change boolEquivZMod2.symm (0 + permActZMod2 1 (fun j ↦ boolEquivZMod2 (x j)) i) = x i
  simp [permActZMod2_one]

private theorem foldedActFun_mul {n : ℕ} (g h : FoldedAutGroup n) (x : Fin n → Bool) :
    foldedActFun (g * h) x = foldedActFun g (foldedActFun h x) := funext fun i ↦ by
  simp only [foldedActFun, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    toAdd_mul, foldedActHom_apply, toAdd_ofAdd, Pi.add_apply, Equiv.apply_symm_apply]
  congr 1
  have h1 : permActZMod2 g.right (Multiplicative.toAdd h.left +
      permActZMod2 h.right (fun j ↦ boolEquivZMod2 (x j))) i =
      permActZMod2 g.right (Multiplicative.toAdd h.left) i +
        permActZMod2 (g.right * h.right) (fun j ↦ boolEquivZMod2 (x j)) i := by
    rw [permActZMod2_add, Pi.add_apply, permActZMod2_mul]
  change (Multiplicative.toAdd g.left i + permActZMod2 g.right (Multiplicative.toAdd h.left) i) +
      permActZMod2 (g.right * h.right) (fun j ↦ boolEquivZMod2 (x j)) i =
    Multiplicative.toAdd g.left i + permActZMod2 g.right (Multiplicative.toAdd h.left +
      permActZMod2 h.right (fun j ↦ boolEquivZMod2 (x j))) i
  rw [h1, add_assoc]

private theorem vertexEquivQuotF2_foldedActFun {n : ℕ} (g : FoldedAutGroup n) (x : Fin n → Bool) :
    vertexEquivQuotF2 n (foldedActFun g x) =
      Submodule.Quotient.mk (liftZMod2 (Multiplicative.toAdd g.left)) +
        Submodule.Quotient.mk (fun k ↦
          liftZMod2 (fun j ↦ boolEquivZMod2 (x j)) (g.right.symm k)) := by
  rw [vertexEquivQuotF2_apply, ← Submodule.Quotient.mk_add, quotF2_mk_eq_iff]
  refine ⟨-liftZMod2 (fun j ↦ boolEquivZMod2 (x j)) (g.right.symm 0), fun k ↦ ?_⟩
  simp only [Pi.add_apply]
  have hfold : (fun i ↦ boolEquivZMod2 (foldedActFun g x i)) =
      Multiplicative.toAdd g.left + permActZMod2 g.right (fun j ↦ boolEquivZMod2 (x j)) :=
    funext fun i ↦ by simp [foldedActFun]
  rw [hfold, liftZMod2_add, liftZMod2_permActZMod2]
  ring

private theorem foldedActFun_preserves_adj {n : ℕ} (g : FoldedAutGroup n) {x y : Fin n → Bool} :
    (foldedHypercubeGraph n).Adj (foldedActFun g x) (foldedActFun g y) ↔
      (foldedHypercubeGraph n).Adj x y := by
  have hbi : Function.Bijective (foldedActFun g) :=
    Function.bijective_iff_has_inverse.mpr ⟨foldedActFun g⁻¹,
      fun z ↦ by rw [← foldedActFun_mul, inv_mul_cancel, foldedActFun_one],
      fun z ↦ by rw [← foldedActFun_mul, mul_inv_cancel, foldedActFun_one]⟩
  rw [← (foldedHypercubeGraph_iso_quot n).map_rel_iff,
      ← (foldedHypercubeGraph_iso_quot n).map_rel_iff]
  change (foldedHypercubeQuotGraph n).Adj (vertexEquivQuotF2 n (foldedActFun g x))
      (vertexEquivQuotF2 n (foldedActFun g y)) ↔
    (foldedHypercubeQuotGraph n).Adj (vertexEquivQuotF2 n x) (vertexEquivQuotF2 n y)
  rw [foldedHypercubeQuotGraph_adj, foldedHypercubeQuotGraph_adj,
    (vertexEquivQuotF2 n).injective.ne_iff, (vertexEquivQuotF2 n).injective.ne_iff,
    hbi.injective.ne_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [vertexEquivQuotF2_foldedActFun, vertexEquivQuotF2_foldedActFun, add_sub_add_left_eq_sub,
    vertexEquivQuotF2_apply, vertexEquivQuotF2_apply,
    ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨g.right.symm k, ?_⟩
    rw [quotF2_mk_eq_iff] at hk ⊢
    rcases hk with ⟨c, hc⟩
    refine ⟨c, fun r ↦ ?_⟩
    have hgr := hc (g.right r)
    simp only [Pi.sub_apply, Equiv.symm_apply_apply] at hgr ⊢
    rw [pi_single_perm g.right.symm, Equiv.symm_symm]
    exact hgr
  · rintro ⟨k, hk⟩
    refine ⟨g.right k, ?_⟩
    rw [quotF2_mk_eq_iff] at hk ⊢
    rcases hk with ⟨c, hc⟩
    refine ⟨c, fun r ↦ ?_⟩
    have hgr := hc (g.right.symm r)
    simp only [Pi.sub_apply] at hgr ⊢
    rw [pi_single_perm g.right k r]
    exact hgr

/-- Group homomorphism $C_2^n \rtimes S_{n+1} \to \mathrm{Aut}(FQ_n)$. -/
def foldedAutGroupToGraphAut (n : ℕ) :
    FoldedAutGroup n →* (foldedHypercubeGraph n ≃g foldedHypercubeGraph n) where
  toFun g :=
    { toFun := foldedActFun g
      invFun := foldedActFun g⁻¹
      left_inv := fun x ↦ by rw [← foldedActFun_mul, inv_mul_cancel, foldedActFun_one]
      right_inv := fun x ↦ by rw [← foldedActFun_mul, mul_inv_cancel, foldedActFun_one]
      map_rel_iff' := foldedActFun_preserves_adj g }
  map_one' := RelIso.ext fun x ↦ foldedActFun_one x
  map_mul' g h := RelIso.ext fun x ↦ foldedActFun_mul g h x

@[simp]
theorem foldedAutGroupToGraphAut_apply {n : ℕ} (g : FoldedAutGroup n) (x : Fin n → Bool)
    (i : Fin n) :
    foldedAutGroupToGraphAut n g x i =
      boolEquivZMod2.symm
        (Multiplicative.toAdd g.left i + permActZMod2 g.right (fun j ↦ boolEquivZMod2 (x j)) i) :=
  by rfl

/-- Explicit action of a translation `SemidirectProduct.inl u` in `FoldedAutGroup n`. -/
theorem foldedAutGroupToGraphAut_inl_apply {n : ℕ} (u : Multiplicative (Fin n → ZMod 2))
    (x : Fin n → Bool) (i : Fin n) :
    foldedAutGroupToGraphAut n (SemidirectProduct.inl u) x i =
      xor (x i) (Multiplicative.toAdd u i == 1) := by
  rw [foldedAutGroupToGraphAut_apply]
  change boolEquivZMod2.symm
    (Multiplicative.toAdd u i + permActZMod2 1 (fun j ↦ boolEquivZMod2 (x j)) i) = _
  rw [permActZMod2_one, boolEquivZMod2_symm_add, Equiv.symm_apply_apply, Bool.xor_comm]
  congr 1

/-- Every vertex can be translated to the all-`false` vertex by a translation in
`FoldedAutGroup n`. -/
theorem exists_foldedAut_translation_to_false {n : ℕ} (v : Fin n → Bool) :
    ∃ u : Multiplicative (Fin n → ZMod 2),
      foldedAutGroupToGraphAut n (SemidirectProduct.inl u) v = fun _ ↦ false := by
  refine ⟨Multiplicative.ofAdd (fun i ↦ boolEquivZMod2 (v i)), funext fun i ↦ ?_⟩
  rw [foldedAutGroupToGraphAut_inl_apply, toAdd_ofAdd]
  cases v i <;> rfl

/-- The action of `FoldedAutGroup n` on `FQ_n` is faithful for all `n ≠ 1`. -/
theorem foldedAutGroupToGraphAut_injective {n : ℕ} (hn : n ≠ 1) :
    Function.Injective (foldedAutGroupToGraphAut n) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hfun : ∀ x : Fin n → Bool, foldedActFun g x = x := fun x ↦ DFunLike.congr_fun hg x
  have hu : g.left = 1 := by
    apply Multiplicative.toAdd.injective; funext i
    have h0 := congrFun (hfun (fun _ ↦ false)) i
    simp only [foldedActFun, boolEquivZMod2_false] at h0
    have hperm0 : permActZMod2 g.right (0 : Fin n → ZMod 2) i = 0 := by
      rw [permActZMod2_apply, liftZMod2_zero_vec]; simp
    change boolEquivZMod2.symm (Multiplicative.toAdd g.left i +
      permActZMod2 g.right (0 : Fin n → ZMod 2) i) = false at h0
    rw [hperm0, add_zero] at h0
    simpa using congrArg boolEquivZMod2 h0
  have hσ : g.right = 1 := by
    by_cases hn0 : n = 0
    · subst hn0; exact Equiv.ext fun k ↦ Fin.ext (by omega)
    · refine Equiv.ext fun k ↦ ?_
      have hk : (Submodule.Quotient.mk (Pi.single (g.right k) (1 : ZMod 2)) : QuotF2 n) =
          Submodule.Quotient.mk (Pi.single k 1) := by
        let x := (vertexEquivQuotF2 n).symm (Submodule.Quotient.mk (Pi.single k 1))
        have hx : vertexEquivQuotF2 n x = Submodule.Quotient.mk (Pi.single k 1) :=
          (vertexEquivQuotF2 n).apply_symm_apply _
        have hfx := congrArg (vertexEquivQuotF2 n) (hfun x)
        rw [vertexEquivQuotF2_foldedActFun, hu] at hfx
        change (Submodule.Quotient.mk (liftZMod2 (0 : Fin n → ZMod 2)) : QuotF2 n) + _ = _ at hfx
        rw [liftZMod2_zero_vec, Submodule.Quotient.mk_zero, zero_add] at hfx
        rw [← hx, ← hfx, quotF2_mk_eq_iff]
        rw [vertexEquivQuotF2_apply, quotF2_mk_eq_iff] at hx
        rcases hx with ⟨c, hc⟩
        exact ⟨-c, fun r ↦ by rw [pi_single_perm]; linear_combination -(hc (g.right.symm r))⟩
      rw [quotF2_mk_eq_iff] at hk
      rcases hk with ⟨c, hc⟩
      by_contra hne
      have hcard : ({g.right k, k} : Finset (Fin (n + 1))).card <
          (Finset.univ : Finset (Fin (n + 1))).card := by
        calc ({g.right k, k} : Finset (Fin (n + 1))).card ≤ 2 := Finset.card_le_two
          _ < n + 1 := by omega
          _ = (Finset.univ : Finset (Fin (n + 1))).card := by simp
      rcases Finset.exists_mem_notMem_of_card_lt_card hcard with ⟨r, _, hr⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hc0 := hc r
      simp only [Pi.single_eq_of_ne hr.1, Pi.single_eq_of_ne hr.2, sub_self] at hc0
      have hc1 := hc k
      have hk_ne : k ≠ g.right k := Ne.symm hne
      simp only [Pi.single_eq_of_ne hk_ne, Pi.single_eq_same, zero_sub] at hc1
      rw [← hc0] at hc1; exact absurd hc1 (by decide)
  exact SemidirectProduct.ext hu hσ

private def localEvenSubset {n : ℕ} (x : Fin n → Bool) : Finset (Fin (n + 1)) :=
  if Even (vertexSupport x).card then (vertexSupport x).map (Fin.succEmb n)
  else insert 0 ((vertexSupport x)ᶜ.map (Fin.succEmb n))

private theorem coordHypercube_eq_localEvenSubset {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a₀ : R) (b : Fin (n + 1) → R) (x : Fin n → Bool) :
    coordHypercube a₀ b x = a₀ + ∑ k ∈ localEvenSubset x, b k := by
  by_cases h : Even (vertexSupport x).card
  · rw [coordHypercube_apply_even _ _ h, localEvenSubset,
      ite_eq_left_iff.mpr (fun h' ↦ absurd h h'), Finset.sum_map]; rfl
  · rw [coordHypercube_apply_odd _ _ h, localEvenSubset,
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), Finset.sum_insert (by simp), Finset.sum_map]
    simp [add_assoc]

private def evenCoordVec {n : ℕ} (x : Fin n → Bool) : Fin (n + 1) → ZMod 2 :=
  fun k ↦ if k ∈ localEvenSubset x then 1 else 0

private theorem mk_evenCoordVec {n : ℕ} (x : Fin n → Bool) :
    (Submodule.Quotient.mk (evenCoordVec x) : QuotF2 n) = vertexEquivQuotF2 n x := by
  rw [vertexEquivQuotF2_apply, quotF2_mk_eq_iff]
  by_cases he : Even (vertexSupport x).card
  · refine ⟨0, fun k ↦ Fin.cases (by simp [evenCoordVec, localEvenSubset, he]) (fun i ↦ ?_) k⟩
    have hmem : i.succ ∈ localEvenSubset x ↔ x i = true := by
      simp [localEvenSubset, he, Fin.succEmb]
    simp only [evenCoordVec, hmem, liftZMod2_succ]; cases x i <;> decide
  · refine ⟨1, fun k ↦ Fin.cases (by simp [evenCoordVec, localEvenSubset, he]) (fun i ↦ ?_) k⟩
    have hmem : i.succ ∈ localEvenSubset x ↔ x i = false := by
      simp [localEvenSubset, he, Fin.succEmb]
    simp only [evenCoordVec, hmem, liftZMod2_succ]; cases x i <;> decide

private theorem sum_evenCoordVec {n : ℕ} (hn : Even n) (x : Fin n → Bool) :
    ∑ k : Fin (n + 1), evenCoordVec x k = 0 := by
  simp only [evenCoordVec, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  have hev : Even (localEvenSubset x).card := by
    by_cases h : Even (vertexSupport x).card
    · simp [localEvenSubset, h]
    · rw [localEvenSubset, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h),
        Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_compl,
        Fintype.card_fin]
      have hle : (vertexSupport x).card ≤ n := by simpa using Finset.card_le_univ (vertexSupport x)
      rcases hn with ⟨m, rfl⟩; rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩
      exact ⟨m - k, by omega⟩
  rcases hev with ⟨m, hm⟩; rw [hm]; push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc (m : ZMod 2) + (m : ZMod 2) = 2 * (m : ZMod 2) := by ring
    _ = 0 := by rw [h2, zero_mul]

/-- Coordinate-action formula for even `n`: composing `coordHypercube a₀ b` with the
permutation automorphism `SemidirectProduct.inr σ` permutes the parameters `b` to `b ∘ σ`. -/
theorem coordHypercube_comp_foldedAut_perm {n : ℕ} (hn : Even n) {R : Type*} [AddCommMonoid R]
    (a₀ : R) (b : Fin (n + 1) → R) (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n → Bool) :
    coordHypercube a₀ b (foldedAutGroupToGraphAut n (SemidirectProduct.inr σ) x) =
      coordHypercube a₀ (b ∘ σ) x := by
  let y := foldedAutGroupToGraphAut n (SemidirectProduct.inr σ) x
  have hmk : (Submodule.Quotient.mk (evenCoordVec y) : QuotF2 n) =
      Submodule.Quotient.mk (fun k ↦ evenCoordVec x (σ.symm k)) := by
    rw [mk_evenCoordVec]
    change vertexEquivQuotF2 n (foldedActFun (SemidirectProduct.inr σ) x) = _
    rw [vertexEquivQuotF2_foldedActFun]
    change (Submodule.Quotient.mk (liftZMod2 (0 : Fin n → ZMod 2)) : QuotF2 n) + _ = _
    rw [liftZMod2_zero_vec, Submodule.Quotient.mk_zero, zero_add]
    have hx := mk_evenCoordVec x
    rw [vertexEquivQuotF2_apply, quotF2_mk_eq_iff] at hx
    rcases hx with ⟨c, hc⟩
    rw [quotF2_mk_eq_iff]
    exact ⟨-c, fun k ↦ by
      simp only [SemidirectProduct.right_inr]; linear_combination -(hc (σ.symm k))⟩
  rw [quotF2_mk_eq_iff] at hmk
  rcases hmk with ⟨c, hc⟩
  have hsum : ∑ k : Fin (n + 1), (evenCoordVec y k - evenCoordVec x (σ.symm k)) = 0 := by
    rw [Finset.sum_sub_distrib, sum_evenCoordVec hn y,
      Equiv.sum_comp σ.symm (evenCoordVec x), sum_evenCoordVec hn x, sub_self]
  have hc0 : c = 0 := by
    have hsum' : ∑ _k : Fin (n + 1), c = 0 := by
      rw [← hsum]; exact Finset.sum_congr rfl fun k _ ↦ (hc k).symm
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum'
    rcases hn with ⟨m, rfl⟩
    have hodd : ((m + m + 1 : ℕ) : ZMod 2) = 1 := by
      push_cast; have h2 : (2 : ZMod 2) = 0 := by decide
      calc (m : ZMod 2) + (m : ZMod 2) + 1 = 2 * (m : ZMod 2) + 1 := by ring
        _ = 1 := by rw [h2, zero_mul, zero_add]
    rw [hodd, one_mul] at hsum'; exact hsum'
  have hsub : localEvenSubset y = (localEvenSubset x).map σ.toEmbedding := by
    ext k
    have hk : evenCoordVec y k = evenCoordVec x (σ.symm k) :=
      sub_eq_zero.mp (hc0 ▸ hc k)
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hky
      refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
      by_contra hkx; simp [evenCoordVec, hky, hkx] at hk
    · rintro ⟨r, hr, rfl⟩
      have hr' : evenCoordVec y (σ r) = 1 := by simpa [evenCoordVec, hr] using hk
      by_contra hny; simp [evenCoordVec, hny] at hr'
  rw [coordHypercube_eq_localEvenSubset, coordHypercube_eq_localEvenSubset, hsub, Finset.sum_map]
  rfl

private theorem common_neighbor_foldedHypercube {n : ℕ} (hn : 4 ≤ n) (x : Fin n → Bool)
    {i j : Fin n} (hij : i ≠ j) {z : Fin n → Bool}
    (hu : (foldedHypercubeGraph n).Adj (flipBit i x) z)
    (hv : (foldedHypercubeGraph n).Adj (flipBit j x) z) :
    z = x ∨ z = flipBit i (flipBit j x) := by
  have hpick : ∀ k : Fin n, ∃ r : Fin n, r ≠ i ∧ r ≠ j ∧ r ≠ k := fun k ↦ by
    have hcard : ({i, j, k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      calc ({i, j, k} : Finset (Fin n)).card ≤ 3 := by
            grw [Finset.card_insert_le, Finset.card_le_two]
        _ < n := by omega
        _ = (Finset.univ : Finset (Fin n)).card := by simp
    rcases Finset.exists_mem_notMem_of_card_lt_card hcard with ⟨r, _, hr⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact ⟨r, hr.1, hr.2.1, hr.2.2⟩
  rw [foldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit] at hu hv
  rcases hu with ⟨a, rfl⟩ | ⟨_, rfl⟩
  · rcases hv with ⟨b, hb⟩ | ⟨_, hanti⟩
    · by_cases hai : a = i
      · subst hai; left; exact flipBit_flipBit a x
      · by_cases haj : a = j
        · subst haj; right; rw [flipBit_comm]
        · exfalso
          have hbi : b ≠ i := fun h ↦ by
            subst h; have := congrFun hb j; simp [hij.symm, Ne.symm haj] at this
          have := congrFun hb i; simp [Ne.symm hai, hij, hbi.symm] at this
    · exfalso
      rcases hpick a with ⟨r, hri, hrj, hra⟩
      have := congrFun hanti r; simp [hri, hrj, hra] at this
  · rcases hv with ⟨b, hb⟩ | ⟨_, hanti⟩
    · exfalso
      rcases hpick b with ⟨r, hri, hrj, hrb⟩
      have := congrFun hb r; simp [hri, hrj, hrb] at this
    · exfalso; have := congrFun hanti i; simp [hij] at this

private theorem foldedEmb_eq_id_of_fix_basis {n : ℕ} (hn : 4 ≤ n)
    (φ : GraphEmbedding (SimpleGraph.hypercubeGraph n) (foldedHypercubeGraph n))
    (h0 : φ.1 (fun _ ↦ false) = fun _ ↦ false)
    (h1 : ∀ i : Fin n, φ.1 (flipBit i (fun _ ↦ false)) = flipBit i (fun _ ↦ false)) :
    ∀ x : Fin n → Bool, φ.1 x = x := by
  intro x
  suffices h : ∀ k (y : Fin n → Bool), (vertexSupport y).card = k → φ.1 y = y from h _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · have hy0 : y = fun _ ↦ false := by
          rw [← vertexOfSubset_vertexSupport y, Finset.card_eq_zero.mp hy, vertexOfSubset_empty]
        rw [hy0, h0]
      · rcases Finset.card_eq_one.mp hy with ⟨i, hi⟩
        have hyi : y = flipBit i (fun _ ↦ false) := by
          apply (vertexEquivFinset n).injective; simp [hi, vertexSupport_flipBit_of_false]
        rw [hyi, h1 i]
    · rcases Finset.one_lt_card.mp (by omega : 1 < (vertexSupport y).card) with ⟨i, hi, j, hj, hij⟩
      have hyi : y i = true := mem_vertexSupport.mp hi
      have hyj : y j = true := mem_vertexSupport.mp hj
      have hu_eq : φ.1 (flipBit i y) = flipBit i y := ih _ (by
        rw [vertexSupport_flipBit_of_true hyi, Finset.card_erase_of_mem hi, hy]; omega) _ rfl
      have hv_eq : φ.1 (flipBit j y) = flipBit j y := ih _ (by
        rw [vertexSupport_flipBit_of_true hyj, Finset.card_erase_of_mem hj, hy]; omega) _ rfl
      have hw_eq : φ.1 (flipBit i (flipBit j y)) = flipBit i (flipBit j y) := by
        have hyji : flipBit j y i = true := by simp [hij, hyi]
        exact ih _ (by
          rw [vertexSupport_flipBit_of_true hyji,
            Finset.card_erase_of_mem (mem_vertexSupport.mpr hyji),
            vertexSupport_flipBit_of_true hyj, Finset.card_erase_of_mem hj, hy]; omega) _ rfl
      have hadj_u : (foldedHypercubeGraph n).Adj (flipBit i y) (φ.1 y) := by
        rw [← hu_eq]
        exact φ.1.map_rel (hypercubeGraph_adj_iff_flipBit.mpr ⟨i, (flipBit_flipBit i y).symm⟩)
      have hadj_v : (foldedHypercubeGraph n).Adj (flipBit j y) (φ.1 y) := by
        rw [← hv_eq]
        exact φ.1.map_rel (hypercubeGraph_adj_iff_flipBit.mpr ⟨j, (flipBit_flipBit j y).symm⟩)
      rcases common_neighbor_foldedHypercube hn y hij hadj_u hadj_v with hEq | hEq
      · exact hEq
      · exfalso
        have hne : y ≠ flipBit i (flipBit j y) := fun heq ↦ by
          have := congrFun heq i; simp [hij] at this
        exact hne (φ.2 (hEq.trans hw_eq.symm))

private theorem foldedAutGroup_exists_of_embedding {n : ℕ} (hn : Even n)
    (φ : GraphEmbedding (SimpleGraph.hypercubeGraph n) (foldedHypercubeGraph n)) :
    ∃ g : FoldedAutGroup n, ∀ x : Fin n → Bool, φ.1 x = foldedAutGroupToGraphAut n g x := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨1, fun _ ↦ Subsingleton.elim _ _⟩
  · by_cases hn2 : n = 2
    · subst hn2
      let e : Equiv.Perm (Fin 2 → Bool) :=
        Equiv.ofBijective φ.1 (Finite.injective_iff_bijective.mp φ.2)
      let F : FoldedAutGroup 2 → Equiv.Perm (Fin 2 → Bool) :=
        fun g ↦ (foldedAutGroupToGraphAut 2 g).toEquiv
      have hFinj : Function.Injective F := fun _ _ h ↦
        foldedAutGroupToGraphAut_injective (by omega) (RelIso.ext fun x ↦ Equiv.congr_fun h x)
      have hcard : Fintype.card (FoldedAutGroup 2) = Fintype.card (Equiv.Perm (Fin 2 → Bool)) := by
        rw [card_foldedAutGroup, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]; decide
      rcases ((Fintype.bijective_iff_injective_and_card F).mpr ⟨hFinj, hcard⟩).2 e with ⟨g, hg⟩
      exact ⟨g, fun x ↦ (Equiv.congr_fun hg x).symm⟩
    · have hn4 : 4 ≤ n := by rcases hn with ⟨m, rfl⟩; omega
      obtain ⟨u, hu⟩ := exists_foldedAut_translation_to_false (φ.1 (fun _ ↦ false))
      let ψ₁ : GraphEmbedding (SimpleGraph.hypercubeGraph n) (foldedHypercubeGraph n) :=
        ⟨(foldedAutGroupToGraphAut n (SemidirectProduct.inl u)).toHom.comp φ.1,
          (foldedAutGroupToGraphAut n (SemidirectProduct.inl u)).injective.comp φ.2⟩
      have hψ₁0 : ψ₁.1 (fun _ ↦ false) = fun _ ↦ false := hu
      let basisVec : Fin (n + 1) → (Fin n → Bool) :=
        Fin.cases (antipode (fun _ ↦ false)) (fun i ↦ flipBit i (fun _ ↦ false))
      have hnbr : ∀ i : Fin n, ∃ k : Fin (n + 1),
          ψ₁.1 (flipBit i (fun _ ↦ false)) = basisVec k := fun i ↦ by
        have hadj := ψ₁.1.map_rel (hypercubeGraph_adj_iff_flipBit.mpr ⟨i, rfl⟩ :
          (SimpleGraph.hypercubeGraph n).Adj (fun _ ↦ false) (flipBit i (fun _ ↦ false)))
        rw [hψ₁0, foldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit] at hadj
        rcases hadj with ⟨j, hj⟩ | ⟨_, hanti⟩
        · exact ⟨j.succ, hj⟩
        · exact ⟨0, hanti⟩
      choose f hf using hnbr
      have hfinj : Function.Injective f := fun i₁ i₂ h ↦ by
        have hEq : ψ₁.1 (flipBit i₁ (fun _ ↦ false)) = ψ₁.1 (flipBit i₂ (fun _ ↦ false)) := by
          rw [hf i₁, hf i₂, h]
        have hfl := ψ₁.2 hEq
        by_contra hne; have := congrFun hfl i₁; simp [hne] at this
      have hScard : (Finset.univ.image f).card < (Finset.univ : Finset (Fin (n + 1))).card := by
        rw [Finset.card_image_of_injective _ hfinj]; simp
      rcases Finset.exists_mem_notMem_of_card_lt_card hScard with ⟨k₀, _, hk₀⟩
      let σfun : Fin (n + 1) → Fin (n + 1) := Fin.cases k₀ f
      have hσinj : Function.Injective σfun := fun a b hab ↦
        Fin.cases (Fin.cases (fun _ ↦ rfl) (fun j h ↦ absurd (Finset.mem_image.mpr
          ⟨j, Finset.mem_univ j, h.symm⟩) hk₀) b)
          (fun i ↦ Fin.cases (fun h ↦ absurd (Finset.mem_image.mpr
            ⟨i, Finset.mem_univ i, h⟩) hk₀) (fun j h ↦ congrArg Fin.succ (hfinj h)) b) a hab
      let σ : Equiv.Perm (Fin (n + 1)) :=
        Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσinj)
      have hbk : ∀ r : Fin (n + 1),
          vertexEquivQuotF2 n (basisVec r) = Submodule.Quotient.mk (Pi.single r 1) := fun r ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) r
        · rw [vertexEquivQuotF2_apply, quotF2_mk_eq_iff]
          exact ⟨1, fun t ↦ Fin.cases (by simp [basisVec]) (fun i ↦ by simp [basisVec]) t⟩
        · rw [vertexEquivQuotF2_apply, quotF2_mk_eq_iff]
          refine ⟨0, fun t ↦ Fin.cases (by simp [basisVec]) (fun i ↦ ?_) t⟩
          by_cases hij : i = j
          · subst hij; simp [basisVec]
          · have hne' : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
            simp [basisVec, hij, hne']
      have hσ_basis : ∀ k : Fin (n + 1),
          foldedAutGroupToGraphAut n (SemidirectProduct.inr σ) (basisVec k) =
            basisVec (σ k) := fun k ↦ by
        apply (vertexEquivQuotF2 n).injective
        rw [hbk (σ k)]
        change vertexEquivQuotF2 n (foldedActFun (SemidirectProduct.inr σ) (basisVec k)) = _
        rw [vertexEquivQuotF2_foldedActFun]
        change (Submodule.Quotient.mk (liftZMod2 (0 : Fin n → ZMod 2)) : QuotF2 n) + _ = _
        rw [liftZMod2_zero_vec, Submodule.Quotient.mk_zero, zero_add]
        have hbk' := hbk k
        rw [vertexEquivQuotF2_apply, quotF2_mk_eq_iff] at hbk'
        rcases hbk' with ⟨c, hc⟩
        rw [quotF2_mk_eq_iff]
        refine ⟨c, fun t ↦ ?_⟩
        simp only [SemidirectProduct.right_inr]
        rw [pi_single_perm]
        exact hc (σ.symm t)
      let g_inv : FoldedAutGroup n := (SemidirectProduct.inr σ)⁻¹ * SemidirectProduct.inl u
      let ψ₂ : GraphEmbedding (SimpleGraph.hypercubeGraph n) (foldedHypercubeGraph n) :=
        ⟨(foldedAutGroupToGraphAut n g_inv).toHom.comp φ.1,
          (foldedAutGroupToGraphAut n g_inv).injective.comp φ.2⟩
      have hψ₂_eq : ∀ x, ψ₂.1 x =
          (foldedAutGroupToGraphAut n (SemidirectProduct.inr σ)).symm (ψ₁.1 x) := fun x ↦ by
        change foldedAutGroupToGraphAut n ((SemidirectProduct.inr σ)⁻¹ * SemidirectProduct.inl u)
          (φ.1 x) = _
        rw [map_mul, map_inv]; rfl
      have hψ₂0 : ψ₂.1 (fun _ ↦ false) = fun _ ↦ false := by
        rw [hψ₂_eq, hψ₁0]
        apply (foldedAutGroupToGraphAut n (SemidirectProduct.inr σ)).injective
        rw [RelIso.apply_symm_apply]
        funext i; symm; rw [foldedAutGroupToGraphAut_apply]
        change boolEquivZMod2.symm (0 + permActZMod2 σ (0 : Fin n → ZMod 2) i) = false
        rw [zero_add, permActZMod2_apply, liftZMod2_zero_vec]; simp
      have hψ₂1 : ∀ i : Fin n, ψ₂.1 (flipBit i (fun _ ↦ false)) = flipBit i (fun _ ↦ false) := by
        intro i; rw [hψ₂_eq]
        apply (foldedAutGroupToGraphAut n (SemidirectProduct.inr σ)).injective
        rw [RelIso.apply_symm_apply, hf i]
        exact (hσ_basis i.succ).symm
      have hid := foldedEmb_eq_id_of_fix_basis hn4 ψ₂ hψ₂0 hψ₂1
      refine ⟨g_inv⁻¹, fun x ↦ ?_⟩
      have hx : foldedAutGroupToGraphAut n g_inv (φ.1 x) = x := hid x
      rw [map_inv]
      change φ.1 x = (foldedAutGroupToGraphAut n g_inv).symm x
      have hx' := congrArg (foldedAutGroupToGraphAut n g_inv).symm hx
      rw [RelIso.symm_apply_apply] at hx'
      exact hx'

/-- For even `n`, $\mathrm{Aut}(FQ_n) \cong C_2^n \rtimes S_{n+1}$. -/
noncomputable def foldedHypercubeAutEquiv {n : ℕ} (hn : Even n) :
    (foldedHypercubeGraph n ≃g foldedHypercubeGraph n) ≃* FoldedAutGroup n :=
  (MulEquiv.ofBijective (foldedAutGroupToGraphAut n)
    ⟨foldedAutGroupToGraphAut_injective (by rcases hn with ⟨m, rfl⟩; omega), fun ψ ↦ by
      let φ : GraphEmbedding (SimpleGraph.hypercubeGraph n) (foldedHypercubeGraph n) :=
        ⟨ψ.toHom.comp (SimpleGraph.Hom.ofLE (hypercubeGraph_le_foldedHypercubeGraph n)),
          ψ.injective⟩
      rcases foldedAutGroup_exists_of_embedding hn φ with ⟨g, hg⟩
      exact ⟨g, RelIso.ext fun x ↦ (hg x).symm⟩⟩).symm

@[simp]
theorem foldedHypercubeAutEquiv_symm_apply {n : ℕ} (hn : Even n) (g : FoldedAutGroup n) :
    (foldedHypercubeAutEquiv hn).symm g = foldedAutGroupToGraphAut n g := by rfl

theorem card_foldedHypercubeAut {n : ℕ} (hn : Even n) :
    Fintype.card (foldedHypercubeGraph n ≃g foldedHypercubeGraph n) =
      2 ^ n * (n + 1).factorial := by
  rw [Fintype.card_congr (foldedHypercubeAutEquiv hn).toEquiv, card_foldedAutGroup]

/-- The standard graph embedding $Q_n \hookrightarrow FQ_n$. -/
def hypercubeToFoldedEmb (n : ℕ) :
    GraphEmbedding (SimpleGraph.hypercubeGraph n) (foldedHypercubeGraph n) :=
  ⟨SimpleGraph.Hom.ofLE (hypercubeGraph_le_foldedHypercubeGraph n), Function.injective_id⟩

/-- For even `n`, graph embeddings $Q_n \hookrightarrow FQ_n$ are in canonical bijection with
$\mathrm{Aut}(FQ_n)$. -/
noncomputable def foldedGraphEmbeddingEquivAut {n : ℕ} (hn : Even n) :
    GraphEmbedding (SimpleGraph.hypercubeGraph n) (foldedHypercubeGraph n) ≃
      (foldedHypercubeGraph n ≃g foldedHypercubeGraph n) :=
  (Equiv.ofBijective
    (fun ψ : foldedHypercubeGraph n ≃g foldedHypercubeGraph n ↦
      (⟨ψ.toHom.comp (hypercubeToFoldedEmb n).1, ψ.injective⟩ :
        GraphEmbedding (SimpleGraph.hypercubeGraph n) (foldedHypercubeGraph n)))
    ⟨fun _ _ h ↦ RelIso.ext fun x ↦ congrArg (fun e ↦ e.1 x) h, fun φ ↦ by
      rcases foldedAutGroup_exists_of_embedding hn φ with ⟨g, hg⟩
      exact ⟨foldedAutGroupToGraphAut n g,
        Subtype.ext (DFunLike.ext _ _ fun x ↦ (hg x).symm)⟩⟩).symm

@[simp]
theorem foldedGraphEmbeddingEquivAut_symm_apply {n : ℕ} (hn : Even n)
    (ψ : foldedHypercubeGraph n ≃g foldedHypercubeGraph n) (x : Fin n → Bool) :
    ((foldedGraphEmbeddingEquivAut hn).symm ψ).1 x = ψ x := by rfl

theorem card_foldedGraphEmbedding {n : ℕ} (hn : Even n) :
    Fintype.card (GraphEmbedding (SimpleGraph.hypercubeGraph n) (foldedHypercubeGraph n)) =
      2 ^ n * (n + 1).factorial := by
  rw [Fintype.card_congr (foldedGraphEmbeddingEquivAut hn), card_foldedHypercubeAut hn]

/-! ### Section 4: Automorphism group of $H_j FQ_n$ for odd $n$ -/

/-- Canonical `Fintype` instance on automorphisms of `hierarchicalFoldedHypercubeGraph n j`. -/
noncomputable instance instFintypeHierarchicalAut (n : ℕ) (j : Fin n) :
    Fintype (hierarchicalFoldedHypercubeGraph n j ≃g hierarchicalFoldedHypercubeGraph n j) :=
  have : Finite (hierarchicalFoldedHypercubeGraph n j ≃g
      hierarchicalFoldedHypercubeGraph n j) :=
    Finite.of_injective (fun e ↦ (e : (Fin n → Bool) → (Fin n → Bool))) DFunLike.coe_injective
  Fintype.ofFinite _

/-- Canonical `Fintype` instance on graph embeddings $Q_n \hookrightarrow H_j FQ_n$. -/
noncomputable instance instFintypeHierarchicalGraphEmbedding (n : ℕ) (j : Fin n) :
    Fintype (GraphEmbedding (SimpleGraph.hypercubeGraph n)
      (hierarchicalFoldedHypercubeGraph n j)) :=
  Fintype.ofFinite _

/-- The `i`-th coordinate of `Fin n` other than `j`. -/
def otherCoord {n : ℕ} (j : Fin n) (i : Fin (n - 1)) : Fin n :=
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne')
  Fin.cast hn ((Fin.cast hn.symm j).succAbove i)

theorem otherCoord_ne {n : ℕ} (j : Fin n) (i : Fin (n - 1)) : otherCoord j i ≠ j := by
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne')
  intro h
  have h' : (Fin.cast hn.symm j).succAbove i = Fin.cast hn.symm j := by
    apply Fin.ext
    simpa [otherCoord] using congrArg Fin.val h
  exact Fin.succAbove_ne _ _ h'

theorem otherCoord_injective {n : ℕ} (j : Fin n) : Function.Injective (otherCoord j) := by
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne')
  intro i₁ i₂ h
  exact Fin.succAbove_right_injective (Fin.ext (by simpa [otherCoord] using congrArg Fin.val h))

private theorem exists_otherCoord_of_ne {n : ℕ} {j k : Fin n} (hk : k ≠ j) :
    ∃ i : Fin (n - 1), otherCoord j i = k := by
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne')
  have hk' : Fin.cast hn.symm k ≠ Fin.cast hn.symm j := fun h ↦
    hk (Fin.ext (by simpa using congrArg Fin.val h))
  rcases Fin.exists_succAbove_eq hk' with ⟨i, hi⟩
  refine ⟨i, Fin.ext ?_⟩
  simpa [otherCoord] using congrArg Fin.val hi

/-- Coordinate-splitting equivalence `(Fin n → Bool) ≃ Bool × (Fin (n - 1) → Bool)` separating
coordinate `j` from the remaining `n - 1` coordinates. -/
def splitCoordEquiv {n : ℕ} (j : Fin n) : (Fin n → Bool) ≃ Bool × (Fin (n - 1) → Bool) where
  toFun x := (x j, fun i ↦ x (otherCoord j i))
  invFun p k :=
    have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne')
    Fin.succAboveCases (Fin.cast hn.symm j) p.1 p.2 (Fin.cast hn.symm k)
  left_inv x := funext fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp
    · rcases exists_otherCoord_of_ne hkj with ⟨i, rfl⟩; simp [otherCoord]
  right_inv p := by ext <;> simp [otherCoord]

@[simp] theorem splitCoordEquiv_apply_fst {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    (splitCoordEquiv j x).1 = x j := by rfl

@[simp] theorem splitCoordEquiv_apply_snd {n : ℕ} (j : Fin n) (x : Fin n → Bool)
    (i : Fin (n - 1)) : (splitCoordEquiv j x).2 i = x (otherCoord j i) := by rfl

private theorem splitCoordEquiv_flipBit_self {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    splitCoordEquiv j (flipBit j x) = (!(splitCoordEquiv j x).1, (splitCoordEquiv j x).2) := by
  ext
  · simp
  · simp [otherCoord_ne]

private theorem splitCoordEquiv_flipBit_other {n : ℕ} (j : Fin n) (i : Fin (n - 1))
    (x : Fin n → Bool) :
    splitCoordEquiv j (flipBit (otherCoord j i) x) =
      ((splitCoordEquiv j x).1, flipBit i (splitCoordEquiv j x).2) := by
  ext
  · simp [(otherCoord_ne j i).symm]
  · rename_i r
    by_cases hri : r = i
    · subst hri; simp
    · simp [hri, (otherCoord_injective j).ne hri]

/-- Graph isomorphism $H_j FQ_n \cong K_2 \mathbin{\square} FQ_{n-1}$ obtained by splitting off
coordinate `j`. -/
def hierarchicalFoldedIsoBoxProd {n : ℕ} (j : Fin n) :
    hierarchicalFoldedHypercubeGraph n j ≃g
      (⊤ : SimpleGraph Bool) □ foldedHypercubeGraph (n - 1) where
  toEquiv := splitCoordEquiv j
  map_rel_iff' := by
    intro x y
    rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj, foldedHypercubeGraph_adj,
      hypercubeGraph_adj_iff_flipBit, hierarchicalFoldedHypercubeGraph_adj,
      hypercubeGraph_adj_iff_flipBit]
    constructor
    · rintro (⟨hneq, heq_snd⟩ | ⟨⟨i, hi⟩ | ⟨hne_snd, hanti_snd⟩, heq_fst⟩)
      · refine Or.inl ⟨j, (splitCoordEquiv j).injective ?_⟩
        rw [splitCoordEquiv_flipBit_self]
        exact Prod.ext (by cases hx : x j <;> cases hy : y j <;> simp_all) heq_snd.symm
      · refine Or.inl ⟨otherCoord j i, (splitCoordEquiv j).injective ?_⟩
        rw [splitCoordEquiv_flipBit_other]
        exact Prod.ext heq_fst.symm hi
      · refine Or.inr ⟨fun h ↦ hne_snd (congrArg (fun v ↦ (splitCoordEquiv j v).2) h), heq_fst,
          fun k hk ↦ ?_⟩
        rcases exists_otherCoord_of_ne hk with ⟨i, rfl⟩
        simpa [antipode_apply] using congrFun hanti_snd i
    · rintro (⟨k, rfl⟩ | ⟨hne, hj, hrest⟩)
      · by_cases hkj : k = j
        · subst hkj; rw [splitCoordEquiv_flipBit_self]
          exact Or.inl ⟨by cases x k <;> simp, rfl⟩
        · rcases exists_otherCoord_of_ne hkj with ⟨i, rfl⟩
          rw [splitCoordEquiv_flipBit_other]
          exact Or.inr ⟨Or.inl ⟨i, rfl⟩, rfl⟩
      · refine Or.inr ⟨Or.inr ⟨fun heq ↦ hne ((splitCoordEquiv j).injective (Prod.ext hj heq)),
          funext fun i ↦ by rw [antipode_apply]; exact hrest (otherCoord j i) (otherCoord_ne j i)⟩,
          hj⟩

@[simp]
theorem hierarchicalFoldedIsoBoxProd_apply {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    hierarchicalFoldedIsoBoxProd j x = splitCoordEquiv j x := by rfl

private theorem foldedHypercube_walk_decomp {m : ℕ} {u v : Fin m → Bool}
    (w : (foldedHypercubeGraph m).Walk u v) :
    ∃ (a : ℕ) (c : Fin m → ℕ),
      a + ∑ i : Fin m, c i = w.length ∧
      ∀ i : Fin m, boolEquivZMod2 (v i) - boolEquivZMod2 (u i) = ((c i + a : ℕ) : ZMod 2) := by
  induction w with
  | nil => exact ⟨0, fun _ ↦ 0, by simp, fun _ ↦ by simp⟩
  | @cons u x v h w' ih =>
    rcases ih with ⟨a, c, hlen, hmod⟩
    rw [foldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit] at h
    have hsub : ∀ p q : ZMod 2, p - q = p - (q + 1) + 1 := by decide
    rcases h with ⟨j, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨a, Function.update c j (c j + 1), ?_, fun i ↦ ?_⟩
      · have hsum : ∑ i : Fin m, Function.update c j (c j + 1) i = (∑ i : Fin m, c i) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ c (Finset.mem_univ j), Function.update_self,
            Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
          omega
        rw [hsum, SimpleGraph.Walk.length_cons]; omega
      · have hi := hmod i
        by_cases hij : i = j
        · subst hij
          simp only [flipBit_apply_same, boolEquivZMod2_not, Function.update_self] at hi ⊢
          push_cast at hi ⊢; rw [hsub, hi]; ring
        · simpa [flipBit_apply_ne hij, Function.update_of_ne hij] using hi
    · refine ⟨a + 1, c, by rw [SimpleGraph.Walk.length_cons]; omega, fun i ↦ ?_⟩
      have hi := hmod i
      simp only [antipode_apply, boolEquivZMod2_not] at hi ⊢
      push_cast at hi ⊢; rw [hsub, hi]; ring

private theorem zmod2_natCast_eq_zero_iff (k : ℕ) : (k : ZMod 2) = 0 ↔ Even k := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private theorem foldedHypercube_closed_walk_odd_length_ge {m : ℕ} {x : Fin m → Bool}
    (w : (foldedHypercubeGraph m).Walk x x) (hodd : Odd w.length) : m + 1 ≤ w.length := by
  rcases foldedHypercube_walk_decomp w with ⟨a, c, hlen, hmod⟩
  have heven_ca : ∀ i : Fin m, Even (c i + a) := fun i ↦ by
    have hi := hmod i; rw [sub_self] at hi
    exact (zmod2_natCast_eq_zero_iff (c i + a)).mp hi.symm
  have hodd_a : Odd a := by
    by_contra h
    have ha : Even a := Nat.not_odd_iff_even.mp h
    have hsum : Even (∑ i : Fin m, c i) := by
      rw [even_iff_two_dvd]
      exact Finset.dvd_sum fun i _ ↦ even_iff_two_dvd.mp ((Nat.even_add.mp (heven_ca i)).mpr ha)
    exact Nat.not_even_iff_odd.mpr hodd (hlen ▸ ha.add hsum)
  have ha1 : 1 ≤ a := by rcases hodd_a with ⟨t, rfl⟩; omega
  have hc1 : ∀ i : Fin m, 1 ≤ c i := fun i ↦ by
    rcases hodd_a with ⟨t, rfl⟩; rcases heven_ca i with ⟨s, hs⟩; omega
  have hsum_ge : m ≤ ∑ i : Fin m, c i :=
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, c i := Finset.sum_le_sum fun i _ ↦ hc1 i
  omega

private theorem boxProd_walk_proj {m : ℕ} {p q : Bool × (Fin m → Bool)}
    (w : ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph m).Walk p q) :
    ∃ (k : ℕ) (w₂ : (foldedHypercubeGraph m).Walk p.2 q.2),
      k + w₂.length = w.length ∧ boolEquivZMod2 q.1 - boolEquivZMod2 p.1 = (k : ZMod 2) := by
  induction w with
  | nil => exact ⟨0, .nil, by simp, by simp⟩
  | @cons p q r h w' ih =>
    rcases p with ⟨b₁, x₁⟩; rcases q with ⟨b', x'⟩; rcases r with ⟨b₂, x₂⟩
    rcases ih with ⟨k, w₂, hlen, hmod⟩
    rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj] at h
    rcases h with ⟨hb, rfl⟩ | ⟨hx, rfl⟩
    · refine ⟨k + 1, w₂, by rw [SimpleGraph.Walk.length_cons]; omega, ?_⟩
      have hnb : b' = !b₁ := by cases b₁ <;> cases b' <;> simp_all
      subst hnb; rw [boolEquivZMod2_not] at hmod; push_cast
      rw [(show ∀ p q : ZMod 2, p - q = p - (q + 1) + 1 by decide), hmod]
    · exact ⟨k, .cons hx w₂,
        by rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]; omega, hmod⟩

private theorem boxProd_no_k2_edge_walk {m : ℕ} (hm : Even m) (b : Bool) (x : Fin m → Bool) :
    IsEmpty { w : ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph m).Walk (!b, x) (b, x) //
      w.length = m } := by
  refine ⟨fun ⟨w, hlen⟩ ↦ ?_⟩
  rcases boxProd_walk_proj w with ⟨k, w₂, hklen, hmod⟩
  dsimp only at hmod; rw [boolEquivZMod2_not] at hmod
  have hk1 : (k : ZMod 2) = 1 :=
    ((show ∀ a : ZMod 2, a - (a + 1) = 1 by decide) _).symm.trans hmod |>.symm
  have hodd_k : Odd k := by
    by_contra h
    rw [(zmod2_natCast_eq_zero_iff k).mpr (Nat.not_odd_iff_even.mp h)] at hk1
    exact absurd hk1 (by decide)
  have hodd_w2 : Odd w₂.length := by
    rcases hm with ⟨t, rfl⟩; rcases hodd_k with ⟨s, rfl⟩; exact ⟨t - s - 1, by omega⟩
  have hge := foldedHypercube_closed_walk_odd_length_ge w₂ hodd_w2; omega

private theorem exists_hypercube_walk_of_subset {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) :
    ∃ w : (SimpleGraph.hypercubeGraph m).Walk x (fun i ↦ if i ∈ S then !x i else x i),
      w.length = S.card := by
  induction S using Finset.induction_on generalizing x with
  | empty => exact ⟨.nil, rfl⟩
  | @insert j S hj ih =>
    rcases ih (flipBit j x) with ⟨w, hw⟩
    have hadj : (SimpleGraph.hypercubeGraph m).Adj x (flipBit j x) :=
      hypercubeGraph_adj_iff_flipBit.mpr ⟨j, rfl⟩
    have heq : (fun i ↦ if i ∈ S then !(flipBit j x i) else flipBit j x i) =
        fun i ↦ if i ∈ insert j S then !x i else x i := funext fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij]
    exact ⟨(SimpleGraph.Walk.cons hadj w).copy rfl heq,
      by simp [SimpleGraph.Walk.length_cons, hw, Finset.card_insert_of_notMem hj]⟩

private theorem boxProd_fq_edge_has_walk {m : ℕ} (hm : 1 ≤ m) (b : Bool)
    {x y : Fin m → Bool} (hxy : (foldedHypercubeGraph m).Adj x y) :
    ∃ w : ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph m).Walk (b, y) (b, x),
      w.length = m := by
  let hom : foldedHypercubeGraph m →g (⊤ : SimpleGraph Bool) □ foldedHypercubeGraph m :=
    ⟨fun z ↦ (b, z), fun h ↦ Or.inr ⟨h, rfl⟩⟩
  rw [foldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit] at hxy
  rcases hxy with ⟨i, rfl⟩ | ⟨_, rfl⟩
  · rcases exists_hypercube_walk_of_subset (Finset.univ.erase i) (flipBit i x) with ⟨w₁, hw₁⟩
    have htarget : (fun r ↦ if r ∈ Finset.univ.erase i then !(flipBit i x r)
        else flipBit i x r) = antipode x := funext fun r ↦ by
      by_cases hri : r = i
      · subst hri; simp
      · simp [hri]
    let w₁' : (foldedHypercubeGraph m).Walk (flipBit i x) (antipode x) :=
      (w₁.map (SimpleGraph.Hom.ofLE (hypercubeGraph_le_foldedHypercubeGraph m))).copy rfl htarget
    have hanti : (foldedHypercubeGraph m).Adj (antipode x) x :=
      foldedHypercubeGraph_adj.mpr (Or.inr ⟨antipode_ne_self hm x, (antipode_antipode x).symm⟩)
    let w := w₁'.append (.cons hanti .nil)
    refine ⟨w.map hom, ?_⟩
    simp only [w, w₁', SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil,
      hw₁, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  · rcases exists_hypercube_walk_of_subset (Finset.univ : Finset (Fin m)) (antipode x) with
      ⟨w₁, hw₁⟩
    have htarget : (fun r ↦ if r ∈ (Finset.univ : Finset (Fin m)) then !(antipode x r)
        else antipode x r) = x := funext fun r ↦ by simp
    let w : (foldedHypercubeGraph m).Walk (antipode x) x :=
      (w₁.map (SimpleGraph.Hom.ofLE (hypercubeGraph_le_foldedHypercubeGraph m))).copy rfl htarget
    exact ⟨w.map hom, by
      rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map,
        hw₁, Finset.card_univ, Fintype.card_fin]⟩

private theorem boxProd_aut_preserves_k2 {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m)
    (φ : ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph m) ≃g
      ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph m))
    (b : Bool) (x : Fin m → Bool) :
    φ (!b, x) = (!(φ (b, x)).1, (φ (b, x)).2) := by
  have hadj := φ.map_rel_iff.mpr (SimpleGraph.boxProd_adj.mpr (Or.inl ⟨by cases b <;> simp, rfl⟩) :
    ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph m).Adj (b, x) (!b, x))
  rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj] at hadj
  rcases hadj with ⟨hb, hx⟩ | ⟨hx, hb⟩
  · exact Prod.ext (by cases h1 : (φ (b, x)).1 <;> cases h2 : (φ (!b, x)).1 <;> simp_all) hx.symm
  · exfalso
    rcases boxProd_fq_edge_has_walk (by omega) (φ (b, x)).1 hx with ⟨w, hw⟩
    let w_back : ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph m).Walk (!b, x) (b, x) :=
      (w.map φ.symm.toHom).copy
        (by change φ.symm ((φ (b, x)).1, (φ (!b, x)).2) = (!b, x)
            rw [show ((φ (b, x)).1, (φ (!b, x)).2) = φ (!b, x) from Prod.ext hb rfl,
              RelIso.symm_apply_apply])
        (by change φ.symm ((φ (b, x)).1, (φ (b, x)).2) = (b, x)
            rw [show ((φ (b, x)).1, (φ (b, x)).2) = φ (b, x) from rfl, RelIso.symm_apply_apply])
    exact (boxProd_no_k2_edge_walk hm b x).false ⟨w_back, by
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hw]⟩

private def boxProdAutProdHom (m : ℕ) :
    (foldedHypercubeGraph m ≃g foldedHypercubeGraph m) × Equiv.Perm Bool →*
      (((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph m) ≃g
        ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph m)) where
  toFun p :=
    { toFun := fun v ↦ (p.2 v.1, p.1 v.2)
      invFun := fun v ↦ (p.2.symm v.1, p.1.symm v.2)
      left_inv := fun ⟨b, x⟩ ↦ Prod.ext (p.2.symm_apply_apply b) (p.1.symm_apply_apply x)
      right_inv := fun ⟨b, x⟩ ↦ Prod.ext (p.2.apply_symm_apply b) (p.1.apply_symm_apply x)
      map_rel_iff' := by
        rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
        simp only [SimpleGraph.boxProd_adj, SimpleGraph.top_adj, Equiv.coe_fn_mk,
          p.1.map_rel_iff, ne_eq, p.2.injective.eq_iff, p.1.injective.eq_iff] }
  map_one' := RelIso.ext fun ⟨_, _⟩ ↦ rfl
  map_mul' _ _ := RelIso.ext fun ⟨_, _⟩ ↦ rfl

private theorem boxProdAutProdHom_bijective {m : ℕ} (hm : Even m) :
    Function.Bijective (boxProdAutProdHom m) := by
  constructor
  · intro p q h
    refine Prod.ext (RelIso.ext fun x ↦ ?_) (Equiv.ext fun b ↦ ?_)
    · exact congrArg Prod.snd (DFunLike.congr_fun h (false, x))
    · exact congrArg Prod.fst (DFunLike.congr_fun h (b, fun _ ↦ false))
  · intro φ
    by_cases hm0 : m = 0
    · subst hm0
      let τ : Equiv.Perm Bool :=
        { toFun := fun b ↦ (φ (b, fun _ ↦ false)).1
          invFun := fun b ↦ (φ.symm (b, fun _ ↦ false)).1
          left_inv := fun b ↦ by
            have h1 : φ (b, fun _ ↦ false) = ((φ (b, fun _ ↦ false)).1, fun _ ↦ false) :=
              Prod.ext rfl (Subsingleton.elim _ _)
            simp [← h1]
          right_inv := fun b ↦ by
            have h1 : φ.symm (b, fun _ ↦ false) =
                ((φ.symm (b, fun _ ↦ false)).1, fun _ ↦ false) :=
              Prod.ext rfl (Subsingleton.elim _ _)
            simp [← h1] }
      refine ⟨(1, τ), RelIso.ext fun ⟨b, x⟩ ↦ Prod.ext ?_ (Subsingleton.elim _ _)⟩
      have hx : x = fun _ ↦ false := Subsingleton.elim _ _
      subst hx; rfl
    · have hm2 : 2 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
      have hfst_const : ∀ x : Fin m → Bool, (φ (false, x)).1 = (φ (false, fun _ ↦ false)).1 := by
        intro x
        suffices h : ∀ k (y : Fin m → Bool), (vertexSupport y).card = k →
            (φ (false, y)).1 = (φ (false, fun _ ↦ false)).1 from h _ x rfl
        intro k
        induction k with
        | zero =>
          intro y hy
          rw [← vertexOfSubset_vertexSupport y, Finset.card_eq_zero.mp hy, vertexOfSubset_empty]
        | succ k ih =>
          intro y hy
          rcases Finset.card_pos.mp (by omega : 0 < (vertexSupport y).card) with ⟨i, hi⟩
          have hyi : y i = true := mem_vertexSupport.mp hi
          have hprev := ih (flipBit i y) (by
            rw [vertexSupport_flipBit_of_true hyi, Finset.card_erase_of_mem hi, hy]; rfl)
          have hadj := φ.map_rel_iff.mpr (Or.inr ⟨foldedHypercubeGraph_adj.mpr (Or.inl
            (hypercubeGraph_adj_iff_flipBit.mpr ⟨i, (flipBit_flipBit i y).symm⟩)), rfl⟩ :
            ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph m).Adj
              (false, flipBit i y) (false, y))
          rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj] at hadj
          rcases hadj with ⟨hb, hx⟩ | ⟨_, hb⟩
          · exfalso
            have hk2 := boxProd_aut_preserves_k2 hm hm2 φ false (flipBit i y)
            have h1 : (φ (false, y)).1 = !(φ (false, flipBit i y)).1 := by
              cases hA : (φ (false, flipBit i y)).1 <;> cases hB : (φ (false, y)).1 <;> simp_all
            have heq : φ (false, y) = φ (true, flipBit i y) :=
              Prod.ext (h1.trans (congrArg Prod.fst hk2).symm)
                (hx.symm.trans (congrArg Prod.snd hk2).symm)
            have := congrArg Prod.fst (φ.injective heq); simp at this
          · rw [← hb, hprev]
      let b₀ : Bool := (φ (false, fun _ ↦ false)).1
      let τ : Equiv.Perm Bool := if b₀ then Equiv.swap false true else 1
      have hτ_false : τ false = b₀ := by dsimp only [τ]; cases b₀ <;> rfl
      have hτ_true : τ true = !b₀ := by dsimp only [τ]; cases b₀ <;> rfl
      have hφ_fst : ∀ b x, (φ (b, x)).1 = τ b := fun b x ↦ by
        cases b
        · rw [hτ_false]; exact hfst_const x
        · rw [hτ_true]
          simpa [hfst_const x, b₀] using
            congrArg Prod.fst (boxProd_aut_preserves_k2 hm hm2 φ false x)
      have hφ_snd : ∀ b x, (φ (b, x)).2 = (φ (false, x)).2 := fun b x ↦ by
        cases b
        · rfl
        · simpa using congrArg Prod.snd (boxProd_aut_preserves_k2 hm hm2 φ false x)
      let ψfun : (Fin m → Bool) → (Fin m → Bool) := fun x ↦ (φ (false, x)).2
      have hψinj : Function.Injective ψfun := fun x y hxy ↦
        congrArg Prod.snd (φ.injective (Prod.ext ((hfst_const x).trans (hfst_const y).symm) hxy))
      let ψ : foldedHypercubeGraph m ≃g foldedHypercubeGraph m :=
        { toEquiv := Equiv.ofBijective ψfun (Finite.injective_iff_bijective.mp hψinj)
          map_rel_iff' := fun {x y} ↦ by
            have h1 := φ.map_rel_iff (a := (false, x)) (b := (false, y))
            rw [SimpleGraph.boxProd_adj, SimpleGraph.boxProd_adj,
              SimpleGraph.top_adj, SimpleGraph.top_adj] at h1
            simpa [ψfun, (hfst_const x).trans (hfst_const y).symm] using h1 }
      exact ⟨(ψ, τ), RelIso.ext fun ⟨b, x⟩ ↦ Prod.ext (hφ_fst b x).symm (hφ_snd b x).symm⟩

/-- For odd `n`, $\mathrm{Aut}(H_j FQ_n) \cong (C_2^{n-1} \rtimes S_n) \times C_2$. -/
noncomputable def hierarchicalAutEquiv {n : ℕ} (hn : Odd n) (j : Fin n) :
    (hierarchicalFoldedHypercubeGraph n j ≃g hierarchicalFoldedHypercubeGraph n j) ≃*
      HierarchicalAutGroup n :=
  have heven : Even (n - 1) := by rcases hn with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  (graphAutCongr (hierarchicalFoldedIsoBoxProd j)).trans
    ((MulEquiv.ofBijective (boxProdAutProdHom (n - 1))
      (boxProdAutProdHom_bijective heven)).symm.trans
      (MulEquiv.prodCongr (foldedHypercubeAutEquiv heven) (MulEquiv.refl (Equiv.Perm Bool))))

theorem card_hierarchicalAut {n : ℕ} (hn : Odd n) (j : Fin n) :
    Fintype.card (hierarchicalFoldedHypercubeGraph n j ≃g
      hierarchicalFoldedHypercubeGraph n j) = 2 ^ n * n.factorial := by
  rw [Fintype.card_congr (hierarchicalAutEquiv hn j).toEquiv, card_hierarchicalAutGroup hn.pos]

private def permBoolEquivZMod2 : Equiv.Perm Bool ≃* Multiplicative (ZMod 2) where
  toFun e := Multiplicative.ofAdd (boolEquivZMod2 (e false))
  invFun z := if Multiplicative.toAdd z = 1 then Equiv.swap false true else 1
  left_inv e := by revert e; decide
  right_inv z := by
    induction z using Multiplicative.rec with
    | ofAdd a => fin_cases a <;> rfl
  map_mul' e₁ e₂ := by revert e₁ e₂; decide

private theorem permBoolEquivZMod2_apply (e : Equiv.Perm Bool) :
    Multiplicative.toAdd (permBoolEquivZMod2 e) = boolEquivZMod2 (e false) := by rfl

/-- For odd `n`, the hierarchical symmetry group $(C_2^{n-1} \rtimes S_n) \times C_2$ is
isomorphic to the hyperoctahedral group $W(B_n) \cong C_2^n \rtimes S_n$. -/
noncomputable def hierarchicalAutGroupEquivHyperoctahedral {n : ℕ} (hn : Odd n) :
    HierarchicalAutGroup n ≃* Hyperoctahedral n := by
  have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn.pos
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr h1
  let vOf : Hyperoctahedral n → (Fin n → ZMod 2) :=
    fun g k ↦ Multiplicative.toAdd (permBoolEquivZMod2 (g.left k))
  have hpc_one : e.symm.permCongr (1 : Equiv.Perm (Fin n)) = 1 :=
    Equiv.ext fun r ↦ by simp [Equiv.permCongr_apply]
  let Φ : Hyperoctahedral n →* HierarchicalAutGroup n :=
    { toFun := fun g ↦
        (⟨Multiplicative.ofAdd (fun i ↦ vOf g (e i.succ) - vOf g (e 0)),
          e.symm.permCongr g.right⟩,
         permBoolEquivZMod2.symm (Multiplicative.ofAdd (∑ k : Fin n, vOf g k)))
      map_one' := by
        refine Prod.ext (SemidirectProduct.ext ?_ hpc_one) ?_
        · apply Multiplicative.toAdd.injective; funext i; simp [vOf, permBoolEquivZMod2_apply]
        · apply permBoolEquivZMod2.injective; apply Multiplicative.toAdd.injective
          simp [vOf, permBoolEquivZMod2_apply]
      map_mul' := fun g h ↦ by
        have hv_mul : ∀ k : Fin n, vOf (g * h) k = vOf g k + vOf h (g.right⁻¹ k) := fun k ↦ by
          change Multiplicative.toAdd (permBoolEquivZMod2 ((g * h).left k)) = _
          rw [TauCeti.PermutationWreathProduct.mul_left, map_mul, toAdd_mul]; rfl
        apply Prod.ext
        · refine SemidirectProduct.ext ?_ (Equiv.permCongr_mul e.symm g.right h.right)
          apply Multiplicative.toAdd.injective; funext i
          simp only [Prod.fst_mul, SemidirectProduct.mul_left, toAdd_mul, foldedActHom_apply,
            toAdd_ofAdd, Pi.add_apply, permActZMod2_apply]
          have hlift : ∀ r : Fin (n - 1 + 1),
              liftZMod2 (fun j ↦ vOf h (e j.succ) - vOf h (e 0)) r =
                vOf h (e r) - vOf h (e 0) := fun r ↦
            Fin.cases (by simp) (fun _ ↦ liftZMod2_succ _ _) r
          have hsymm : ∀ r : Fin (n - 1 + 1),
              e ((e.symm.permCongr g.right).symm r) = g.right⁻¹ (e r) := fun r ↦ by
            apply g.right.injective
            have h := congrArg e ((e.symm.permCongr g.right).apply_symm_apply r)
            rw [Equiv.permCongr_apply, Equiv.apply_symm_apply] at h
            simpa [Equiv.Perm.inv_def] using h
          rw [hlift, hlift, hv_mul, hv_mul, hsymm, hsymm]; ring
        · apply permBoolEquivZMod2.injective; apply Multiplicative.toAdd.injective
          simp only [Prod.snd_mul, map_mul, toAdd_mul, MulEquiv.apply_symm_apply, toAdd_ofAdd]
          calc ∑ k : Fin n, vOf (g * h) k
              = ∑ k : Fin n, (vOf g k + vOf h (g.right⁻¹ k)) :=
                Finset.sum_congr rfl fun k _ ↦ hv_mul k
            _ = (∑ k : Fin n, vOf g k) + ∑ k : Fin n, vOf h (g.right⁻¹ k) :=
                Finset.sum_add_distrib
            _ = (∑ k : Fin n, vOf g k) + ∑ k : Fin n, vOf h k := by
                rw [Equiv.sum_comp g.right⁻¹ (vOf h)] }
  have hΦinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hg1 : (Φ g).1 = 1 := congrArg Prod.fst hg
    have hg2 : (Φ g).2 = 1 := congrArg Prod.snd hg
    have hright : g.right = 1 :=
      e.symm.permCongr.injective ((congrArg SemidirectProduct.right hg1).trans hpc_one.symm)
    have hconst : ∀ r : Fin (n - 1 + 1), vOf g (e r) = vOf g (e 0) := fun r ↦
      Fin.cases rfl (fun i ↦ sub_eq_zero.mp
        (congrFun (congrArg (fun x ↦ Multiplicative.toAdd x.left) hg1) i)) r
    have hconst' : ∀ k : Fin n, vOf g k = vOf g (e 0) := fun k ↦ by
      simpa using hconst (e.symm k)
    have hsum0 : ∑ k : Fin n, vOf g k = 0 := by
      have h := congrArg (fun x ↦ Multiplicative.toAdd (permBoolEquivZMod2 x)) hg2
      simpa [Φ] using h
    have hv0 : vOf g (e 0) = 0 := by
      have hsum' : (n : ZMod 2) * vOf g (e 0) = 0 := by
        rw [← hsum0]
        calc (n : ZMod 2) * vOf g (e 0) = ∑ _k : Fin n, vOf g (e 0) := by simp
          _ = ∑ k : Fin n, vOf g k := Finset.sum_congr rfl fun k _ ↦ (hconst' k).symm
      rcases hn with ⟨m, rfl⟩
      have hodd : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by
        push_cast; have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul, zero_add]
      rw [hodd, one_mul] at hsum'; exact hsum'
    have hleft : g.left = 1 := funext fun k ↦
      permBoolEquivZMod2.injective (Multiplicative.toAdd.injective (by
        change vOf g k = 0; rw [hconst' k, hv0]))
    exact SemidirectProduct.ext hleft hright
  have hcard : Fintype.card (Hyperoctahedral n) = Fintype.card (HierarchicalAutGroup n) := by
    rw [card_hyperoctahedral, card_hierarchicalAutGroup hn.pos]
  exact (MulEquiv.ofBijective Φ
    ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦinj, hcard⟩)).symm

/-! ### Section 5: Classification of embeddings $Q_n \hookrightarrow H_j FQ_n$ for odd $n$ -/

/-- The standard graph embedding $Q_n \hookrightarrow H_j FQ_n$. -/
def hypercubeToHierarchicalEmb (n : ℕ) (j : Fin n) :
    GraphEmbedding (SimpleGraph.hypercubeGraph n) (hierarchicalFoldedHypercubeGraph n j) :=
  ⟨SimpleGraph.Hom.ofLE (hypercubeGraph_le_hierarchicalFoldedHypercubeGraph n j),
    Function.injective_id⟩

private def splitEmbBoxProd {n : ℕ} (j : Fin n) :
    GraphEmbedding (SimpleGraph.hypercubeGraph n)
      ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph (n - 1)) :=
  ⟨(hierarchicalFoldedIsoBoxProd j).toHom.comp (hypercubeToHierarchicalEmb n j).1,
    (hierarchicalFoldedIsoBoxProd j).injective⟩

private theorem boxProd_emb_fst_const_on_slice {n : ℕ}
    (φ : GraphEmbedding (SimpleGraph.hypercubeGraph n)
      ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph (n - 1)))
    (S : Finset (Fin n))
    (hnbr : ∀ i ∈ S, (φ.1 (flipBit i (fun _ ↦ false))).1 = (φ.1 (fun _ ↦ false)).1)
    {x : Fin n → Bool} (hx : vertexSupport x ⊆ S) :
    (φ.1 x).1 = (φ.1 (fun _ ↦ false)).1 := by
  let b₀ := (φ.1 (fun _ ↦ false)).1
  suffices h : ∀ k (y : Fin n → Bool), vertexSupport y ⊆ S → (vertexSupport y).card = k →
      (φ.1 y).1 = b₀ from h _ x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hyS hy
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · rw [← vertexOfSubset_vertexSupport y, Finset.card_eq_zero.mp hy, vertexOfSubset_empty]
      · rcases Finset.card_eq_one.mp hy with ⟨i, hi⟩
        have hyi : y = flipBit i (fun _ ↦ false) := by
          apply (vertexEquivFinset n).injective; simp [hi, vertexSupport_flipBit_of_false]
        rw [hyi]; exact hnbr i (hyS (by simp [hi]))
    · rcases Finset.one_lt_card.mp (by omega : 1 < (vertexSupport y).card) with
        ⟨i₁, hi₁, i₂, hi₂, hij⟩
      have hsub : ∀ i ∈ vertexSupport y, (φ.1 (flipBit i y)).1 = b₀ := fun i hi ↦ ih _ (by
        rw [vertexSupport_flipBit_of_true (mem_vertexSupport.mp hi),
          Finset.card_erase_of_mem hi, hy]; omega) _
        (by rw [vertexSupport_flipBit_of_true (mem_vertexSupport.mp hi)]
            exact (Finset.erase_subset _ _).trans hyS) rfl
      have h2eq : ∀ i ∈ vertexSupport y, (φ.1 y).1 ≠ b₀ →
          (φ.1 (flipBit i y)).2 = (φ.1 y).2 := fun i hi hne ↦ by
        have hadj := φ.1.map_rel
          (hypercubeGraph_adj_iff_flipBit.mpr ⟨i, (flipBit_flipBit i y).symm⟩)
        rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj] at hadj
        exact hadj.elim And.right (fun h ↦ absurd ((hsub i hi).symm.trans h.2).symm hne)
      by_contra hne
      have hfl := φ.2 (Prod.ext ((hsub i₁ hi₁).trans (hsub i₂ hi₂).symm)
        ((h2eq i₁ hi₁ hne).trans (h2eq i₂ hi₂ hne).symm))
      have := congrFun hfl i₁; simp [hij] at this

private theorem boxProdEmb_classify {n : ℕ} (hn : Odd n)
    (φ : GraphEmbedding (SimpleGraph.hypercubeGraph n)
      ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph (n - 1))) :
    ∃! p : Fin n × (((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph (n - 1)) ≃g
      ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph (n - 1))),
      ∀ x : Fin n → Bool, φ.1 x = p.2 (splitCoordEquiv p.1 x) := by
  have hm_even : Even (n - 1) := by rcases hn with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  by_cases hn1 : n = 1
  · subst hn1
    let j₀ : Fin 1 := 0
    let e : (Fin 1 → Bool) ≃ Bool × (Fin 0 → Bool) :=
      Equiv.ofBijective φ.1 ((Fintype.bijective_iff_injective_and_card φ.1).mpr ⟨φ.2, by simp⟩)
    let ψ : ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph 0) ≃g
        ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph 0) :=
      { toEquiv := (splitCoordEquiv j₀).symm.trans e
        map_rel_iff' := by
          rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
          have hx1 : x₁ = x₂ := Subsingleton.elim _ _; subst hx1
          simp only [Equiv.trans_apply, SimpleGraph.boxProd_adj, SimpleGraph.top_adj,
            foldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit]
          have hbot : ∀ u v : Fin 0 → Bool, ¬ ((∃ i : Fin 0, v = flipBit i u) ∨
              (u ≠ v ∧ v = antipode u)) := fun u v h ↦ by
            rcases h with ⟨i, _⟩ | ⟨hne, _⟩
            · exact Fin.elim0 i
            · exact hne (Subsingleton.elim _ _)
          simp only [hbot, false_and, or_false]
          have hne_iff : ((e ((splitCoordEquiv j₀).symm (b₁, x₁))).1 ≠
              (e ((splitCoordEquiv j₀).symm (b₂, x₁))).1) ↔ b₁ ≠ b₂ :=
            ⟨fun h hEq ↦ h (by subst hEq; rfl), fun h hEq ↦ h (congrArg Prod.fst
              ((splitCoordEquiv j₀).symm.injective
                (e.injective (Prod.ext hEq (Subsingleton.elim _ _)))))⟩
          exact ⟨fun h ↦ ⟨hne_iff.mp h.1, trivial⟩,
            fun h ↦ ⟨hne_iff.mpr h.1, Subsingleton.elim _ _⟩⟩ }
    refine ⟨(j₀, ψ), fun x ↦ by simp [ψ, e], fun ⟨j, ψ'⟩ h ↦ ?_⟩
    have hj : j = j₀ := Subsingleton.elim j j₀
    subst hj
    exact Prod.ext rfl (RelIso.ext fun v ↦ by
      simpa [ψ, e] using (h ((splitCoordEquiv j₀).symm v)).symm)
  · have hn3 : 3 ≤ n := by rcases hn with ⟨k, rfl⟩; omega
    have hm2 : 2 ≤ n - 1 := by omega
    let x₀ : Fin n → Bool := fun _ ↦ false
    let b₀ : Bool := (φ.1 x₀).1
    have hexists_j : ∃ j : Fin n, φ.1 (flipBit j x₀) = (!b₀, (φ.1 x₀).2) := by
      by_contra hno; push Not at hno
      have hall_nbr : ∀ i ∈ (Finset.univ : Finset (Fin n)), (φ.1 (flipBit i x₀)).1 = b₀ := by
        intro i _
        have hadj := φ.1.map_rel (hypercubeGraph_adj_iff_flipBit.mpr ⟨i, rfl⟩ :
          (SimpleGraph.hypercubeGraph n).Adj x₀ (flipBit i x₀))
        rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj] at hadj
        rcases hadj with ⟨hb, hx⟩ | ⟨_, hb⟩
        · exfalso
          apply hno i
          exact Prod.ext
            (by cases h1 : b₀ <;> cases h2 : (φ.1 (flipBit i x₀)).1 <;> simp_all [b₀]) hx.symm
        · exact hb.symm
      have hall : ∀ x : Fin n → Bool, (φ.1 x).1 = b₀ := fun x ↦
        boxProd_emb_fst_const_on_slice φ Finset.univ hall_nbr (Finset.subset_univ _)
      have hcard := Fintype.card_le_of_injective (fun x ↦ (φ.1 x).2)
        (fun x y hxy ↦ φ.2 (Prod.ext ((hall x).trans (hall y).symm) hxy))
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
      have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    rcases hexists_j with ⟨j, hj⟩
    have hother_nbr : ∀ i ∈ Finset.univ.erase j, (φ.1 (flipBit i x₀)).1 = b₀ := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hadj := φ.1.map_rel (hypercubeGraph_adj_iff_flipBit.mpr ⟨i, rfl⟩ :
        (SimpleGraph.hypercubeGraph n).Adj x₀ (flipBit i x₀))
      rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj] at hadj
      rcases hadj with ⟨hb, hx⟩ | ⟨_, hb⟩
      · exfalso
        have hEq : φ.1 (flipBit i x₀) = φ.1 (flipBit j x₀) := by
          rw [hj]
          exact Prod.ext
            (by cases h1 : b₀ <;> cases h2 : (φ.1 (flipBit i x₀)).1 <;> simp_all [b₀]) hx.symm
        have := congrFun (φ.2 hEq) i; simp [hij] at this
      · exact hb.symm
    have hslice_fst : ∀ x : Fin n → Bool, x j = false → (φ.1 x).1 = b₀ := fun x hxj ↦
      boxProd_emb_fst_const_on_slice φ (Finset.univ.erase j) hother_nbr (fun i hi ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ by subst heq; simp [mem_vertexSupport.mp hi] at hxj,
          Finset.mem_univ i⟩)
    have hflip_j : ∀ x : Fin n → Bool, x j = false → φ.1 (flipBit j x) = (!b₀, (φ.1 x).2) := by
      intro x hxj
      suffices h : ∀ k (y : Fin n → Bool), y j = false → (vertexSupport y).card = k →
          φ.1 (flipBit j y) = (!b₀, (φ.1 y).2) from h _ x hxj rfl
      intro k
      induction k with
      | zero =>
        intro y _ hy
        rw [← vertexOfSubset_vertexSupport y, Finset.card_eq_zero.mp hy, vertexOfSubset_empty]
        exact hj
      | succ k ih =>
        intro y hyj hy
        rcases Finset.card_pos.mp (by omega : 0 < (vertexSupport y).card) with ⟨i, hi⟩
        have hyi : y i = true := mem_vertexSupport.mp hi
        have hij : i ≠ j := fun h ↦ by subst h; simp [hyi] at hyj
        let u := flipBit i y
        have huj : u j = false := by simp [u, hij.symm, hyj]
        have ih_u : φ.1 (flipBit j u) = (!b₀, (φ.1 u).2) := ih u huj (by
          rw [vertexSupport_flipBit_of_true hyi, Finset.card_erase_of_mem hi, hy]; rfl)
        have hadj_y := φ.1.map_rel (hypercubeGraph_adj_iff_flipBit.mpr ⟨j, rfl⟩ :
          (SimpleGraph.hypercubeGraph n).Adj y (flipBit j y))
        have hadj_u := φ.1.map_rel (hypercubeGraph_adj_iff_flipBit.mpr
          ⟨i, by simp [u, flipBit_comm]⟩ :
          (SimpleGraph.hypercubeGraph n).Adj (flipBit j u) (flipBit j y))
        rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj] at hadj_y hadj_u
        rw [hslice_fst y hyj] at hadj_y; rw [ih_u] at hadj_u
        rcases hadj_y with ⟨hb, hx⟩ | ⟨_, hb⟩
        · exact Prod.ext
            (by cases h1 : b₀ <;> cases h2 : (φ.1 (flipBit j y)).1 <;> simp_all) hx.symm
        · exfalso
          have hEq : φ.1 (flipBit j y) = φ.1 u := by
            rcases hadj_u with ⟨_, hx⟩ | ⟨_, hb'⟩
            · exact Prod.ext (hb.symm.trans (hslice_fst u huj).symm) hx.symm
            · exfalso
              have hcon : b₀ = !b₀ := hb.trans hb'.symm
              cases b₀ <;> simp at hcon
          have := congrFun (φ.2 hEq) j; simp [u, hij.symm, hyj] at this
    have hfst_symm : ∀ y : Fin (n - 1) → Bool,
        (φ.1 ((splitCoordEquiv j).symm (false, y))).1 = b₀ := fun y ↦
      hslice_fst _ (congrArg Prod.fst ((splitCoordEquiv j).apply_symm_apply (false, y)))
    let ψ₀ : GraphEmbedding (SimpleGraph.hypercubeGraph (n - 1)) (foldedHypercubeGraph (n - 1)) :=
      ⟨⟨fun y ↦ (φ.1 ((splitCoordEquiv j).symm (false, y))).2, fun {y₁ y₂} h ↦ by
        rw [hypercubeGraph_adj_iff_flipBit] at h
        rcases h with ⟨i, rfl⟩
        have hstep : (splitCoordEquiv j).symm (false, flipBit i y₁) =
            flipBit (otherCoord j i) ((splitCoordEquiv j).symm (false, y₁)) := by
          apply (splitCoordEquiv j).injective
          rw [splitCoordEquiv_flipBit_other, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hadj := φ.1.map_rel (hypercubeGraph_adj_iff_flipBit.mpr ⟨otherCoord j i, hstep⟩ :
          (SimpleGraph.hypercubeGraph n).Adj ((splitCoordEquiv j).symm (false, y₁))
            ((splitCoordEquiv j).symm (false, flipBit i y₁)))
        rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj] at hadj
        rcases hadj with ⟨hb, _⟩ | ⟨hfq, _⟩
        · exact absurd ((hfst_symm y₁).trans (hfst_symm (flipBit i y₁)).symm) hb
        · exact hfq⟩,
       fun y₁ y₂ h ↦ congrArg Prod.snd ((splitCoordEquiv j).symm.injective
         (φ.2 (Prod.ext ((hfst_symm y₁).trans (hfst_symm y₂).symm) h)))⟩
    let α := foldedGraphEmbeddingEquivAut hm_even ψ₀
    have hα : ∀ y : Fin (n - 1) → Bool, α y = (φ.1 ((splitCoordEquiv j).symm (false, y))).2 :=
      fun y ↦ congrArg (fun e ↦ e.1 y)
        ((foldedGraphEmbeddingEquivAut hm_even).symm_apply_apply ψ₀)
    let τ : Equiv.Perm Bool := if b₀ then Equiv.swap false true else 1
    have hτ_false : τ false = b₀ := by dsimp only [τ]; cases b₀ <;> rfl
    have hτ_true : τ true = !b₀ := by dsimp only [τ]; cases b₀ <;> rfl
    let ψ := boxProdAutProdHom (n - 1) (α, τ)
    have hφ_eq : ∀ x : Fin n → Bool, φ.1 x = ψ (splitCoordEquiv j x) := fun x ↦ by
      cases hxj : x j
      · have hx_eq : (splitCoordEquiv j).symm (false, (splitCoordEquiv j x).2) = x :=
          (splitCoordEquiv j).injective (by
            rw [Equiv.apply_symm_apply]; exact Prod.ext hxj.symm rfl)
        change φ.1 x = (τ (x j), α (splitCoordEquiv j x).2)
        rw [hxj, hτ_false, hα, hx_eq]; exact Prod.ext (hslice_fst x hxj) rfl
      · let x' := flipBit j x
        have hx'j : x' j = false := by simp [x', hxj]
        have hx'_eq : (splitCoordEquiv j).symm (false, (splitCoordEquiv j x).2) = x' :=
          (splitCoordEquiv j).injective (by
            rw [Equiv.apply_symm_apply]
            exact Prod.ext hx'j.symm (congrArg Prod.snd (splitCoordEquiv_flipBit_self j x)).symm)
        have hfl : φ.1 x = (!b₀, (φ.1 x').2) := by
          simpa [x', flipBit_flipBit] using hflip_j x' hx'j
        change φ.1 x = (τ (x j), α (splitCoordEquiv j x).2)
        rw [hxj, hτ_true, hα, hx'_eq, hfl]
    refine ⟨(j, ψ), hφ_eq, fun ⟨j', ψ'⟩ h' ↦ ?_⟩
    have hj' : j' = j := by
      let χ := ψ⁻¹ * ψ'
      have hχ : ∀ x : Fin n → Bool, χ (splitCoordEquiv j' x) = splitCoordEquiv j x := fun x ↦ by
        change ψ.symm (ψ' (splitCoordEquiv j' x)) = splitCoordEquiv j x
        rw [← h' x, hφ_eq x, RelIso.symm_apply_apply]
      have hk2 := boxProd_aut_preserves_k2 hm_even hm2 χ false (splitCoordEquiv j' x₀).2
      have hstep : (!false, (splitCoordEquiv j' x₀).2) = splitCoordEquiv j' (flipBit j' x₀) := by
        rw [splitCoordEquiv_flipBit_self]; rfl
      rw [hstep, show (false, (splitCoordEquiv j' x₀).2) = splitCoordEquiv j' x₀ from rfl,
        hχ (flipBit j' x₀), hχ x₀] at hk2
      have hfst := congrArg Prod.fst hk2
      simp only [splitCoordEquiv_apply_fst, x₀] at hfst
      by_contra hne; rw [flipBit_apply_ne (Ne.symm hne)] at hfst; simp at hfst
    subst hj'
    exact Prod.ext rfl (RelIso.ext fun v ↦ by
      simpa using (h' ((splitCoordEquiv j').symm v)).symm.trans
        (hφ_eq ((splitCoordEquiv j').symm v)))

/-- For odd `n`, graph embeddings $Q_n \hookrightarrow H_{j_0} FQ_n$ are in bijection with
`Fin n × Aut(H_{j_0} FQ_n)`, where the `Fin n` coordinate selects the distinguished direction. -/
noncomputable def hierarchicalGraphEmbeddingEquiv {n : ℕ} (hn : Odd n) (j₀ : Fin n) :
    GraphEmbedding (SimpleGraph.hypercubeGraph n) (hierarchicalFoldedHypercubeGraph n j₀) ≃
      Fin n × (hierarchicalFoldedHypercubeGraph n j₀ ≃g
        hierarchicalFoldedHypercubeGraph n j₀) := by
  let e₀ := hierarchicalFoldedIsoBoxProd j₀
  let embCongr : GraphEmbedding (SimpleGraph.hypercubeGraph n)
        (hierarchicalFoldedHypercubeGraph n j₀) ≃
      GraphEmbedding (SimpleGraph.hypercubeGraph n)
        ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph (n - 1)) :=
    { toFun := fun φ ↦ ⟨e₀.toHom.comp φ.1, e₀.injective.comp φ.2⟩
      invFun := fun ψ ↦ ⟨e₀.symm.toHom.comp ψ.1, e₀.symm.injective.comp ψ.2⟩
      left_inv := fun φ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ e₀.symm_apply_apply _)
      right_inv := fun ψ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ e₀.apply_symm_apply _) }
  let F : Fin n × (((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph (n - 1)) ≃g
        ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph (n - 1))) →
      GraphEmbedding (SimpleGraph.hypercubeGraph n)
        ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph (n - 1)) :=
    fun p ↦ ⟨p.2.toHom.comp (splitEmbBoxProd p.1).1, p.2.injective.comp (splitEmbBoxProd p.1).2⟩
  have hFbij : Function.Bijective F :=
    ⟨fun p₁ p₂ h ↦ by
       rcases boxProdEmb_classify hn (F p₁) with ⟨p, _, huniq⟩
       exact (huniq p₁ fun _ ↦ rfl).trans (huniq p₂ fun x ↦ congrArg (fun f ↦ f.1 x) h).symm,
     fun φ ↦ by
       rcases boxProdEmb_classify hn φ with ⟨p, hp, _⟩
       exact ⟨p, Subtype.ext (DFunLike.ext _ _ fun x ↦ (hp x).symm)⟩⟩
  exact embCongr.trans
    ((Equiv.ofBijective F hFbij).symm.trans
      (Equiv.prodCongr (Equiv.refl (Fin n)) (graphAutCongr e₀).symm.toEquiv))

theorem card_hierarchicalGraphEmbedding {n : ℕ} (hn : Odd n) (j₀ : Fin n) :
    Fintype.card (GraphEmbedding (SimpleGraph.hypercubeGraph n)
      (hierarchicalFoldedHypercubeGraph n j₀)) = n * (2 ^ n * n.factorial) := by
  rw [Fintype.card_congr (hierarchicalGraphEmbeddingEquiv hn j₀), Fintype.card_prod,
    Fintype.card_fin, card_hierarchicalAut hn j₀]

end Papers.arxiv_2609_26762
