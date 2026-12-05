module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie Cailler, Noé Delorme, Sophie Tourret,
   "Challenging Benchmarks for Diagrammatic Equivalence of Circuits in TPTP and SMT-LIB",
   arXiv:2608.27087, https://arxiv.org/abs/2608.27087. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2608_27087.Circuits

/-!
# Permutation Circuits (PCE) and Simplified Permutation Circuits (SPCE)

Formalization of the PCE and SPCE circuit families, permutation semantics, simplified coherence
equations, derived identity laws, and Coxeter generator decomposition from Section 2.2
("Challenging Equivalence Checking Problems", `main.tex:294–413`) of
Julie Cailler, Noé Delorme, and Sophie Tourret,
*Challenging Benchmarks for Diagrammatic Equivalence of Circuits in TPTP and SMT-LIB*
(`arXiv:2608.27087`).

## Main definitions

* `blockSwap` and `parEquiv`: canonical wire-swap and parallel bijections on `Fin`.
* `pceEquiv` and `pcePerm`: permutation semantics of generator-free circuits
  $\mathbf{Circ}_\varnothing$ in `Equiv.Perm (Fin n)` (`main.tex:304–305`).
* `Perm n` and `PermEquiv`: simplified permutation circuits $\mathbf{Perm}(n)$ and the seven
  simplified coherence equations of Figure 3 (`fig:simpcoherencelaws`, `main.tex:313–406`).
* `Perm.idPow`, `Perm.toCirc`, `Perm.toPerm`, `Perm.adjSwap`, `Perm.ofWord`: arbitrary-width
  identities, embedding into $\mathbf{Circ}_\varnothing$, permutation semantics, and adjacent
  transposition words.

## Main results

* `pce_dom_eq_cod`: every generator-free circuit has equal domain and codomain (`main.tex:304`).
* `pcePerm_of_circEquiv`: soundness of PCE coherence with respect to `Equiv.Perm (Fin n)`.
* `not_seq_comm` and `not_par_comm`: neither $\fatsemi$ nor $\otimes$ is commutative in
  $\mathbf{Circ}_\Sigma$ for any signature $\Sigma$ (`main.tex:150`).
* `instIsEmptyPermZero`: $\mathbf{Perm}(0)$ is empty (`main.tex:326`).
* `PermEquiv.swap_id`, `PermEquiv.seqid_left`, `PermEquiv.seqid_right`: derivation of
  $\sigma \fatsemi (\mathrm{id} \otimes \mathrm{id}) = \sigma$ from `(inv)`, `(seqasso)`, and
  `(idswap)` (`main.tex:330`), and of general sequential identity laws for all $C \in \mathbf{Perm}$
  (`main.tex:327`).
* `PermEquiv.adjSwap_inv`, `PermEquiv.adjSwap_braid`, `PermEquiv.adjSwap_comm`, and
  `PermEquiv.exists_word`: Coxeter relations and adjacent-swap decomposition for $\mathbf{Perm}$.
-/

public section

namespace Papers.arxiv_2608_27087

universe u

/-! ### Block Swaps, Parallel Bijections, and PCE Semantics -/

/-- Block-swap bijection $\sigma_{n, m} : \mathrm{Fin}(n + m) \simeq \mathrm{Fin}(m + n)$
moving the top $n$ wires below the bottom $m$ wires. -/
@[expose]
def blockSwap (n m : ℕ) : Fin (n + m) ≃ Fin (m + n) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)

/-- Parallel composition of bijections
`Fin n₁ ≃ Fin m₁` and `Fin n₂ ≃ Fin m₂` into `Fin (n₁ + n₂) ≃ Fin (m₁ + m₂)`. -/
@[expose]
def parEquiv {n₁ m₁ n₂ m₂ : ℕ} (e₁ : Fin n₁ ≃ Fin m₁) (e₂ : Fin n₂ ≃ Fin m₂) :
    Fin (n₁ + n₂) ≃ Fin (m₁ + m₂) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)

/-- Value formula for `blockSwap n m` on an index `i : Fin (n + m)`. -/
theorem blockSwap_val (n m : ℕ) (i : Fin (n + m)) :
    (blockSwap n m i).val = if i.val < n then m + i.val else i.val - n := by
  unfold blockSwap
  by_cases h : i.val < n
  · have hi : i = Fin.castAdd m ⟨i.val, h⟩ := by ext; rfl
    rw [hi, Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right]
    simp [h]
  · have hi : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := by ext; simp; omega
    rw [hi, Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left]
    simp

/-- Value formula for `parEquiv e₁ e₂` on an index `i : Fin (n₁ + n₂)`. -/
theorem parEquiv_val {n₁ m₁ n₂ m₂ : ℕ} (e₁ : Fin n₁ ≃ Fin m₁) (e₂ : Fin n₂ ≃ Fin m₂)
    (i : Fin (n₁ + n₂)) :
    (parEquiv e₁ e₂ i).val =
      if h : i.val < n₁ then (e₁ ⟨i.val, h⟩).val
      else m₁ + (e₂ ⟨i.val - n₁, by omega⟩).val := by
  unfold parEquiv
  by_cases h : i.val < n₁
  · have hi : i = Fin.castAdd n₂ ⟨i.val, h⟩ := by ext; rfl
    rw [hi, Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
    simp [h]
  · have hi : i = Fin.natAdd n₁ ⟨i.val - n₁, by omega⟩ := by ext; simp; omega
    rw [hi, Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
    simp

/-- Every generator-free circuit (`Circ emptySignature n m`) has equal domain and codomain
(`main.tex:304`). -/
theorem pce_dom_eq_cod {n m : ℕ} (c : Circ emptySignature.{u} n m) : n = m := by
  induction c with
  | gen g => exact PEmpty.elim g
  | id _ => rfl
  | swap _ _ => omega
  | seq _ _ h ih₁ ih₂ => omega
  | par _ _ ih₁ ih₂ => omega

/-- Canonical wire-bijection semantics of a generator-free circuit (`main.tex:305`). -/
@[expose]
def pceEquiv {n m : ℕ} : Circ emptySignature.{u} n m → (Fin n ≃ Fin m)
  | .gen g => PEmpty.elim g
  | .id n => Equiv.refl (Fin n)
  | .swap n m => blockSwap n m
  | .seq c₁ c₂ h => (pceEquiv c₁).trans ((finCongr h).trans (pceEquiv c₂))
  | .par c₁ c₂ => parEquiv (pceEquiv c₁) (pceEquiv c₂)

/-- Permutation semantics of a square generator-free circuit in `Equiv.Perm (Fin n)`
(`main.tex:305`). -/
@[expose]
def pcePerm {n : ℕ} (c : Circ emptySignature.{u} n n) : Equiv.Perm (Fin n) :=
  pceEquiv c

/-- `pcePerm` on the identity circuit is `Equiv.refl`. -/
@[simp]
theorem pcePerm_id (n : ℕ) :
    pcePerm (Circ.id (S := emptySignature.{u}) n) = Equiv.refl (Fin n) := by
  rfl

/-- `pcePerm` on a symmetric block swap $\sigma_{n, n}$ is `blockSwap n n`. -/
@[simp]
theorem pcePerm_swap (n : ℕ) :
    pcePerm (Circ.swap (S := emptySignature.{u}) n n) = blockSwap n n := by
  rfl

/-- Reduction equation for `pceEquiv` on an identity circuit. -/
@[simp]
theorem pceEquiv_id (n : ℕ) :
    pceEquiv (Circ.id (S := emptySignature.{u}) n) = Equiv.refl (Fin n) := by
  rfl

/-- Reduction equation for `pceEquiv` on a block-swap circuit. -/
@[simp]
theorem pceEquiv_swap (n m : ℕ) :
    pceEquiv (Circ.swap (S := emptySignature.{u}) n m) = blockSwap n m := by
  rfl

/-- Reduction equation for `pceEquiv` on a sequential composition. -/
@[simp]
theorem pceEquiv_seq {n₁ m₁ n₂ m₂ : ℕ} (c₁ : Circ emptySignature.{u} n₁ m₁)
    (c₂ : Circ emptySignature.{u} n₂ m₂) (h : m₁ = n₂) :
    pceEquiv (Circ.seq c₁ c₂ h) = (pceEquiv c₁).trans ((finCongr h).trans (pceEquiv c₂)) := by
  rfl

/-- Reduction equation for `pceEquiv` on a parallel composition. -/
@[simp]
theorem pceEquiv_par {n₁ m₁ n₂ m₂ : ℕ} (c₁ : Circ emptySignature.{u} n₁ m₁)
    (c₂ : Circ emptySignature.{u} n₂ m₂) :
    pceEquiv (Circ.par c₁ c₂) = parEquiv (pceEquiv c₁) (pceEquiv c₂) := by
  rfl

private theorem pceEquiv_sym_val (n k m l i : ℕ) (hi₁ : i < (n + k) + (m + l))
    (hi₂ : i < n + (k + m + l)) :
    (blockSwap (n + k) (m + l) ⟨i, hi₁⟩).val =
      (pceEquiv (Circ.seq (S := emptySignature.{u})
        (Circ.seq
          (Circ.par (Circ.id n) (Circ.par (Circ.swap k m) (Circ.id l)))
          (Circ.par (Circ.swap n m) (Circ.swap k l))
          (by omega))
        (Circ.par (Circ.id m) (Circ.par (Circ.swap n l) (Circ.id k)))
        (by omega)) ⟨i, hi₂⟩).val := by
  let L₁ : Fin (n + (k + m + l)) ≃ Fin (n + (m + k + l)) :=
    parEquiv (Equiv.refl (Fin n)) (parEquiv (blockSwap k m) (Equiv.refl (Fin l)))
  let L₂ : Fin ((n + m) + (k + l)) ≃ Fin ((m + n) + (l + k)) :=
    parEquiv (blockSwap n m) (blockSwap k l)
  let L₃ : Fin (m + (n + l + k)) ≃ Fin (m + (l + n + k)) :=
    parEquiv (Equiv.refl (Fin m)) (parEquiv (blockSwap n l) (Equiv.refl (Fin k)))
  change (blockSwap (n + k) (m + l) ⟨i, hi₁⟩).val =
    (L₃ (Fin.cast (by omega) (L₂ (Fin.cast (by omega) (L₁ ⟨i, hi₂⟩))))).val
  have hL₁ : ∀ (x : Fin (n + (k + m + l))),
      (L₁ x).val =
        if x.val < n then x.val
        else if x.val < n + k then n + m + (x.val - n)
        else if x.val < n + k + m then n + (x.val - n - k)
        else x.val := by
    intro x
    simp only [L₁, parEquiv_val, Equiv.refl_apply, blockSwap_val]
    split_ifs <;> omega
  have hL₂ : ∀ (x : Fin ((n + m) + (k + l))),
      (L₂ x).val =
        if x.val < n then m + x.val
        else if x.val < n + m then x.val - n
        else if x.val < n + m + k then m + n + l + (x.val - (n + m))
        else m + n + (x.val - (n + m) - k) := by
    intro x
    simp only [L₂, parEquiv_val, blockSwap_val]
    split_ifs <;> omega
  have hL₃ : ∀ (x : Fin (m + (n + l + k))),
      (L₃ x).val =
        if x.val < m then x.val
        else if x.val < m + n then m + l + (x.val - m)
        else if x.val < m + n + l then m + (x.val - m - n)
        else x.val := by
    intro x
    simp only [L₃, parEquiv_val, Equiv.refl_apply, blockSwap_val]
    split_ifs <;> omega
  rw [blockSwap_val, hL₃]
  have h1 := hL₁ ⟨i, hi₂⟩
  have h2 := hL₂ (Fin.cast (by omega) (L₁ ⟨i, hi₂⟩))
  simp only [Fin.val_cast] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> omega

/-- Diagrammatic equivalence on generator-free circuits preserves wire permutation values. -/
theorem pceEquiv_val_of_circEquiv {n₁ m₁ n₂ m₂ : ℕ}
    {c₁ : Circ emptySignature.{u} n₁ m₁} {c₂ : Circ emptySignature.{u} n₂ m₂}
    (h : CircEquiv c₁ c₂) (i : ℕ) (hi₁ : i < n₁) (hi₂ : i < n₂) :
    (pceEquiv c₁ ⟨i, hi₁⟩).val = (pceEquiv c₂ ⟨i, hi₂⟩).val := by
  induction h generalizing i with
  | refl => rfl
  | symm _ ih => exact (ih i hi₂ hi₁).symm
  | trans hab hbc ih₁ ih₂ =>
    have hmid : i < _ := hab.dom_eq ▸ hi₁
    exact (ih₁ i hi₁ hmid).trans (ih₂ i hmid hi₂)
  | @seq_congr a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' c₁ c₁' c₂ c₂' h₁ h₂ hab hcd ih₁ ih₂ =>
    simp only [pceEquiv_seq, Equiv.trans_apply, finCongr_apply]
    have h1 := ih₁ i hi₁ hi₂
    have hlt₁ : (pceEquiv c₁ ⟨i, hi₁⟩).val < a₂ := by
      have := (pceEquiv c₁ ⟨i, hi₁⟩).isLt; omega
    have hlt₂ : (pceEquiv c₁' ⟨i, hi₂⟩).val < a₂' := by
      have := (pceEquiv c₁' ⟨i, hi₂⟩).isLt; omega
    have h2 := ih₂ (pceEquiv c₁ ⟨i, hi₁⟩).val hlt₁ (by omega)
    have hcast₁ : Fin.cast h₁ (pceEquiv c₁ ⟨i, hi₁⟩) = ⟨(pceEquiv c₁ ⟨i, hi₁⟩).val, hlt₁⟩ := by
      ext; rfl
    have hcast₂ : Fin.cast h₂ (pceEquiv c₁' ⟨i, hi₂⟩) = ⟨(pceEquiv c₁ ⟨i, hi₁⟩).val, by omega⟩ := by
      ext; exact h1.symm
    rw [hcast₁, hcast₂]
    exact h2
  | @par_congr a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' c₁ c₁' c₂ c₂' hab hcd ih₁ ih₂ =>
    simp only [pceEquiv_par, parEquiv_val]
    have hd₁ := hab.dom_eq
    have hc₁ := hab.cod_eq
    by_cases hlt : i < a₁
    · simp only [hlt, ↓reduceDIte, show i < a₁' by omega]
      exact ih₁ i hlt (by omega)
    · simp only [hlt, ↓reduceDIte, show ¬ (i < a₁') by omega]
      have hsub := ih₂ (i - a₁) (by omega) (by omega)
      have heq : (⟨i - a₁', by omega⟩ : Fin a₂') = ⟨i - a₁, by omega⟩ := by
        ext; simp [hd₁]
      rw [heq]; omega
  | seqid_right =>
    simp only [pceEquiv_seq, pceEquiv_id, Equiv.trans_apply, finCongr_refl, Equiv.refl_apply]
  | seqid_left =>
    simp only [pceEquiv_seq, pceEquiv_id, Equiv.trans_apply, finCongr_refl, Equiv.refl_apply]
  | parid_right =>
    simp only [pceEquiv_par, pceEquiv_id, parEquiv_val, hi₂, ↓reduceDIte]
  | parid_left =>
    simp only [pceEquiv_par, pceEquiv_id, parEquiv_val, show ¬ (i < 0) by omega, ↓reduceDIte]
    simp
  | sum n m =>
    simp only [pceEquiv_par, pceEquiv_id, parEquiv_val, Equiv.refl_apply]
    split_ifs <;> omega
  | seqasso c₁ c₂ c₃ h₁₂ h₂₃ =>
    simp only [pceEquiv_seq, Equiv.trans_apply, finCongr_apply]
  | @parasso a₁ b₁ a₂ b₂ a₃ b₃ c₁ c₂ c₃ =>
    simp only [pceEquiv_par, parEquiv_val]
    by_cases h₁ : i < a₁
    · simp only [show i < a₁ + a₂ by omega, h₁, ↓reduceDIte]
    · by_cases h₂ : i < a₁ + a₂
      · simp only [h₂, h₁, show i - a₁ < a₂ by omega, ↓reduceDIte]
      · simp only [h₂, h₁, show ¬ (i - a₁ < a₂) by omega, ↓reduceDIte]
        have heq : (⟨i - (a₁ + a₂), by omega⟩ : Fin a₃) = ⟨i - a₁ - a₂, by omega⟩ := by
          ext; simp; omega
        rw [heq]; omega
  | @inter a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c₁ c₂ c₃ c₄ h₁₂ h₃₄ =>
    simp only [pceEquiv_par, pceEquiv_seq, Equiv.trans_apply, finCongr_apply, parEquiv_val,
      Fin.val_cast]
    by_cases hlt : i < a₁
    · have hlt' : (pceEquiv c₁ ⟨i, hlt⟩).val < b₁ := (pceEquiv c₁ ⟨i, hlt⟩).isLt
      simp only [hlt, ↓reduceDIte, show (pceEquiv c₁ ⟨i, hlt⟩).val < a₂ by omega]
      rfl
    · have hge : ¬ (b₁ + (pceEquiv c₃ ⟨i - a₁, by omega⟩).val < a₂) := by omega
      simp only [hlt, ↓reduceDIte, hge]
      have heq : (⟨b₁ + (pceEquiv c₃ ⟨i - a₁, by omega⟩).val - a₂, by omega⟩ : Fin a₄) =
          Fin.cast h₃₄ (pceEquiv c₃ ⟨i - a₁, by omega⟩) := by
        ext; simp; omega
      rw [heq]
  | inv n m =>
    simp only [pceEquiv_seq, pceEquiv_swap, pceEquiv_id, Equiv.trans_apply, finCongr_refl,
      Equiv.refl_apply, blockSwap_val]
    split_ifs <;> omega
  | @nat a b c k =>
    simp only [pceEquiv_seq, pceEquiv_par, pceEquiv_swap, pceEquiv_id, Equiv.trans_apply,
      finCongr_refl, Equiv.refl_apply, blockSwap_val, parEquiv_val]
    by_cases hlt : i < a
    · have hlt1 : (pceEquiv c ⟨i, hlt⟩).val < b := (pceEquiv c ⟨i, hlt⟩).isLt
      have hge2 : ¬ (k + i < k) := by omega
      simp only [hlt, ↓reduceDIte, ↓reduceIte, hlt1, hge2]
      have heq : (⟨k + i - k, by omega⟩ : Fin a) = ⟨i, hlt⟩ := by ext; simp
      rw [heq]
    · have hge1 : ¬ (b + (i - a) < b) := by omega
      have hlt2 : i - a < k := by omega
      simp only [hlt, ↓reduceDIte, ↓reduceIte, hge1, hlt2]
      omega
  | symid_right n =>
    simp only [pceEquiv_swap, pceEquiv_id, blockSwap_val, Equiv.refl_apply, hi₂, ↓reduceIte]
    omega
  | symid_left n =>
    simp only [pceEquiv_swap, pceEquiv_id, blockSwap_val, Equiv.refl_apply,
      show ¬ (i < 0) by omega, ↓reduceIte]
    omega
  | sym n k m l =>
    exact pceEquiv_sym_val n k m l i hi₁ hi₂

/-- Soundness of PCE: diagrammatically equivalent generator-free circuits induce the same
permutation in `Equiv.Perm (Fin n)` (`main.tex:305`). -/
theorem pcePerm_of_circEquiv {n : ℕ} {c₁ c₂ : Circ emptySignature.{u} n n}
    (h : CircEquiv c₁ c₂) : pcePerm c₁ = pcePerm c₂ := by
  ext i
  exact pceEquiv_val_of_circEquiv h i.val i.isLt i.isLt

/-- Sequential composition is not commutative in $\mathbf{Circ}_\Sigma$ for any signature $\Sigma$
(`main.tex:150`). -/
theorem not_seq_comm (S : CircuitSignature.{u}) :
    ∃ c₁ c₂ : Circ S 3 3, ¬ CircEquiv (Circ.seq c₁ c₂ rfl) (Circ.seq c₂ c₁ rfl) := by
  let a : Circ emptySignature.{u} 3 3 := Circ.par (Circ.swap 1 1) (Circ.id 1)
  let b : Circ emptySignature.{u} 3 3 := Circ.par (Circ.id 1) (Circ.swap 1 1)
  refine ⟨Circ.ofEmpty a, Circ.ofEmpty b, ?_⟩
  intro h
  have h0 : CircEquiv (Circ.seq a b rfl) (Circ.seq b a rfl) := CircEquiv.ofEmpty_iff.mp h
  have hval := pceEquiv_val_of_circEquiv h0 0 (by omega) (by omega)
  have hL : (pceEquiv (Circ.seq a b rfl) ⟨0, by omega⟩).val = 2 := by
    have hv1 : (pceEquiv a ⟨0, by omega⟩).val = 1 := by
      simp only [a, pceEquiv_par, pceEquiv_swap, pceEquiv_id]
      decide
    have h1 : pceEquiv a ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hv1
    simp only [pceEquiv_seq, Equiv.trans_apply, finCongr_refl, Equiv.refl_apply, h1]
    simp only [b, pceEquiv_par, pceEquiv_swap, pceEquiv_id]
    decide
  have hR : (pceEquiv (Circ.seq b a rfl) ⟨0, by omega⟩).val = 1 := by
    have hv1 : (pceEquiv b ⟨0, by omega⟩).val = 0 := by
      simp only [b, pceEquiv_par, pceEquiv_swap, pceEquiv_id]
      decide
    have h1 : pceEquiv b ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hv1
    simp only [pceEquiv_seq, Equiv.trans_apply, finCongr_refl, Equiv.refl_apply, h1]
    simp only [a, pceEquiv_par, pceEquiv_swap, pceEquiv_id]
    decide
  omega

/-- Parallel composition is not commutative in $\mathbf{Circ}_\Sigma$ for any signature $\Sigma$
(`main.tex:150`). -/
theorem not_par_comm (S : CircuitSignature.{u}) :
    ∃ (c₁ : Circ S 2 2) (c₂ : Circ S 1 1), ¬ CircEquiv (Circ.par c₁ c₂) (Circ.par c₂ c₁) := by
  let a : Circ emptySignature.{u} 2 2 := Circ.swap 1 1
  let b : Circ emptySignature.{u} 1 1 := Circ.id 1
  refine ⟨Circ.ofEmpty a, Circ.ofEmpty b, ?_⟩
  intro h
  have h0 : CircEquiv (Circ.par a b) (Circ.par b a) := CircEquiv.ofEmpty_iff.mp h
  have hval := pceEquiv_val_of_circEquiv h0 0 (by omega) (by omega)
  have hL : (pceEquiv (Circ.par a b) ⟨0, by omega⟩).val = 1 := by
    simp only [a, b, pceEquiv_par, pceEquiv_swap, pceEquiv_id, parEquiv_val,
      show (0 : ℕ) < 2 by omega, ↓reduceDIte]
    decide
  have hR : (pceEquiv (Circ.par b a) ⟨0, by omega⟩).val = 0 := by
    simp only [a, b, pceEquiv_par, pceEquiv_swap, pceEquiv_id, parEquiv_val, Equiv.refl_apply]
    decide
  omega

/-! ### Simplified Permutation Circuits `Perm` (SPCE, Section 2.2) -/

/-- Simplified permutation circuits $\mathbf{Perm}(n)$, generated from atomic $\mathrm{id}$ and
$\sigma$ under $\fatsemi$ and $\otimes$ (`main.tex:313–319`). -/
inductive Perm : ℕ → Type
  | id : Perm 1
  | swap : Perm 2
  | seq {n : ℕ} (c₁ c₂ : Perm n) : Perm n
  | par {n₁ n₂ : ℕ} (c₁ : Perm n₁) (c₂ : Perm n₂) : Perm (n₁ + n₂)

/-- Every simplified permutation circuit has at least $1$ wire. -/
theorem Perm.pos {n : ℕ} (c : Perm n) : 1 ≤ n := by
  induction c with
  | id => omega
  | swap => omega
  | seq _ _ ih₁ _ => exact ih₁
  | par _ _ ih₁ ih₂ => omega

/-- The empty circuit ($0$ wires) cannot be represented in $\mathbf{Perm}$ (`main.tex:326`). -/
instance instIsEmptyPermZero : IsEmpty (Perm 0) :=
  ⟨fun c ↦ by have := c.pos; omega⟩

/-- Simplified coherence equivalence $\mathbf{Perm} \vdash C_1 = C_2$, generated by the seven
equations of Figure 3 (`fig:simpcoherencelaws`, `main.tex:341–406`). -/
inductive PermEquiv : ∀ {n₁ n₂ : ℕ}, Perm n₁ → Perm n₂ → Prop
  | refl {n : ℕ} (c : Perm n) : PermEquiv c c
  | symm {n₁ n₂ : ℕ} {c₁ : Perm n₁} {c₂ : Perm n₂} :
      PermEquiv c₁ c₂ → PermEquiv c₂ c₁
  | trans {n₁ n₂ n₃ : ℕ} {c₁ : Perm n₁} {c₂ : Perm n₂} {c₃ : Perm n₃} :
      PermEquiv c₁ c₂ → PermEquiv c₂ c₃ → PermEquiv c₁ c₃
  | seq_congr {n₁ n₂ : ℕ} {c₁ c₂ : Perm n₁} {c₁' c₂' : Perm n₂} :
      PermEquiv c₁ c₁' → PermEquiv c₂ c₂' →
      PermEquiv (Perm.seq c₁ c₂) (Perm.seq c₁' c₂')
  | par_congr {n₁ n₂ n₁' n₂' : ℕ}
      {c₁ : Perm n₁} {c₁' : Perm n₁'} {c₂ : Perm n₂} {c₂' : Perm n₂'} :
      PermEquiv c₁ c₁' → PermEquiv c₂ c₂' →
      PermEquiv (Perm.par c₁ c₂) (Perm.par c₁' c₂')
  /-- Equation `(idid)` (`main.tex:347`): $\mathrm{id} \fatsemi \mathrm{id} = \mathrm{id}$. -/
  | idid : PermEquiv (Perm.seq Perm.id Perm.id) Perm.id
  /-- Equation `(idswap)` (`main.tex:355`):
  $(\mathrm{id} \otimes \mathrm{id}) \fatsemi \sigma = \sigma$. -/
  | idswap : PermEquiv (Perm.seq (Perm.par Perm.id Perm.id) Perm.swap) Perm.swap
  /-- Equation `(seqasso)` (`main.tex:364`):
  $(C_1 \fatsemi C_2) \fatsemi C_3 = C_1 \fatsemi (C_2 \fatsemi C_3)$. -/
  | seqasso {n : ℕ} (c₁ c₂ c₃ : Perm n) :
      PermEquiv (Perm.seq (Perm.seq c₁ c₂) c₃) (Perm.seq c₁ (Perm.seq c₂ c₃))
  /-- Equation `(parasso)` (`main.tex:372`):
  $(C_1 \otimes C_2) \otimes C_3 = C_1 \otimes (C_2 \otimes C_3)$. -/
  | parasso {n₁ n₂ n₃ : ℕ} (c₁ : Perm n₁) (c₂ : Perm n₂) (c₃ : Perm n₃) :
      PermEquiv (Perm.par (Perm.par c₁ c₂) c₃) (Perm.par c₁ (Perm.par c₂ c₃))
  /-- Equation `(inter)` (`main.tex:381`):
  $(C_1 \fatsemi C_2) \otimes (C_3 \fatsemi C_4) = (C_1 \otimes C_3) \fatsemi (C_2 \otimes C_4)$. -/
  | inter {n₁ n₂ : ℕ} (c₁ c₂ : Perm n₁) (c₃ c₄ : Perm n₂) :
      PermEquiv (Perm.par (Perm.seq c₁ c₂) (Perm.seq c₃ c₄))
        (Perm.seq (Perm.par c₁ c₃) (Perm.par c₂ c₄))
  /-- Equation `(inv)` (`main.tex:389`):
  $\sigma \fatsemi \sigma = \mathrm{id} \otimes \mathrm{id}$. -/
  | inv : PermEquiv (Perm.seq Perm.swap Perm.swap) (Perm.par Perm.id Perm.id)
  /-- Equation `(yaba)` (`main.tex:398`):
  $(\sigma \otimes \mathrm{id}) \fatsemi ((\mathrm{id} \otimes \sigma) \fatsemi
  (\sigma \otimes \mathrm{id})) =
  (\mathrm{id} \otimes \sigma) \fatsemi ((\sigma \otimes \mathrm{id}) \fatsemi
  (\mathrm{id} \otimes \sigma))$. -/
  | yaba :
      PermEquiv
        (Perm.seq (n := 3) (Perm.par Perm.swap Perm.id)
          (Perm.seq (n := 3) (Perm.par Perm.id Perm.swap) (Perm.par Perm.swap Perm.id)))
        (Perm.seq (n := 3) (Perm.par Perm.id Perm.swap)
          (Perm.seq (n := 3) (Perm.par Perm.swap Perm.id) (Perm.par Perm.id Perm.swap)))

namespace Perm

/-- The $(k + 1)$-wire identity circuit $\mathrm{id}^{\otimes (k + 1)}$ in $\mathbf{Perm}(k + 1)$,
left-associated so `idPow (k + 1) = par (idPow k) id` has definitional arity `k + 2`. -/
@[expose]
def idPow : (k : ℕ) → Perm (k + 1)
  | 0 => .id
  | k + 1 => .par (idPow k) .id

/-- Recursive step equation for `Perm.idPow`. -/
@[simp]
theorem idPow_succ (k : ℕ) : idPow (k + 1) = .par (idPow k) .id := by
  rfl

/-- Embed a simplified permutation circuit into $\mathbf{Circ}_\varnothing(n, n)$. -/
@[expose]
def toCirc {n : ℕ} : Perm n → Circ emptySignature.{u} n n
  | .id => .id 1
  | .swap => .swap 1 1
  | .seq c₁ c₂ => .seq c₁.toCirc c₂.toCirc rfl
  | .par c₁ c₂ => .par c₁.toCirc c₂.toCirc

/-- Permutation semantics of a simplified permutation circuit in `Equiv.Perm (Fin n)`. -/
@[expose]
def toPerm {n : ℕ} : Perm n → Equiv.Perm (Fin n)
  | .id => Equiv.refl (Fin 1)
  | .swap => blockSwap 1 1
  | .seq c₁ c₂ => c₁.toPerm.trans c₂.toPerm
  | .par c₁ c₂ => parEquiv c₁.toPerm c₂.toPerm

/-- `Perm.toPerm` on `Perm.id` is `Equiv.refl (Fin 1)`. -/
@[simp]
theorem toPerm_id : Perm.id.toPerm = Equiv.refl (Fin 1) := by
  rfl

/-- `Perm.toPerm` on `Perm.swap` is `blockSwap 1 1`. -/
@[simp]
theorem toPerm_swap : Perm.swap.toPerm = blockSwap 1 1 := by
  rfl

/-- `Perm.toPerm` distributes over sequential composition. -/
@[simp]
theorem toPerm_seq {n : ℕ} (c₁ c₂ : Perm n) :
    (Perm.seq c₁ c₂).toPerm = c₁.toPerm.trans c₂.toPerm := by
  rfl

/-- `Perm.toPerm` distributes over parallel composition. -/
@[simp]
theorem toPerm_par {n₁ n₂ : ℕ} (c₁ : Perm n₁) (c₂ : Perm n₂) :
    (Perm.par c₁ c₂).toPerm = parEquiv c₁.toPerm c₂.toPerm := by
  rfl

/-- Embedding `Perm.toCirc` preserves permutation semantics. -/
theorem pcePerm_toCirc {n : ℕ} (c : Perm n) :
    pcePerm (c.toCirc.{u}) = c.toPerm := by
  induction c with
  | id => rfl
  | swap => rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    ext i
    change ((pcePerm c₁.toCirc.{u}).trans (pcePerm c₂.toCirc.{u}) i).val =
      (c₁.toPerm.trans c₂.toPerm i).val
    rw [ih₁, ih₂]
  | par c₁ c₂ ih₁ ih₂ =>
    ext i
    change (parEquiv (pcePerm c₁.toCirc.{u}) (pcePerm c₂.toCirc.{u}) i).val =
      (parEquiv c₁.toPerm c₂.toPerm i).val
    rw [ih₁, ih₂]

/-- Adjacent transposition circuit $s_i \in \mathbf{Perm}(n + 1)$ swapping wires $i$ and $i + 1$,
built left-associated so every recursive branch has definitional arity `n + 1`. -/
@[expose]
def adjSwap : (n : ℕ) → Fin n → Perm (n + 1)
  | 0, i => Fin.elim0 i
  | 1, _ => .swap
  | k + 2, i =>
    if h : i.val = k + 1 then
      Perm.par (n₁ := k + 1) (n₂ := 2) (idPow k) .swap
    else
      Perm.par (n₁ := k + 2) (n₂ := 1) (adjSwap (k + 1) ⟨i.val, by omega⟩) .id

/-- Base equation for `Perm.adjSwap` on `n = 1`. -/
@[simp]
theorem adjSwap_one (i : Fin 1) : adjSwap 1 i = Perm.swap := by
  rfl

/-- Equation lemma for `Perm.adjSwap` on the last generator `i = k + 1`. -/
theorem adjSwap_succ_last (k : ℕ) (i : Fin (k + 2)) (h : i.val = k + 1) :
    adjSwap (k + 2) i = Perm.par (n₁ := k + 1) (n₂ := 2) (idPow k) .swap := by
  simp only [adjSwap, h, ↓reduceDIte]

/-- Equation lemma for `Perm.adjSwap` on an earlier generator `i < k + 1`. -/
theorem adjSwap_succ_ne (k : ℕ) (i : Fin (k + 2)) (h : i.val ≠ k + 1) :
    adjSwap (k + 2) i =
      Perm.par (n₁ := k + 2) (n₂ := 1) (adjSwap (k + 1) ⟨i.val, by omega⟩) .id := by
  simp only [adjSwap, h, ↓reduceDIte]

/-- Sequential product of a list of adjacent swaps in $\mathbf{Perm}(n + 1)$. -/
@[expose]
def ofWord (n : ℕ) : List (Fin n) → Perm (n + 1)
  | [] => idPow n
  | i :: w => .seq (adjSwap n i) (ofWord n w)

/-- Cons equation for `Perm.ofWord`. -/
@[simp]
theorem ofWord_cons (n : ℕ) (i : Fin n) (w : List (Fin n)) :
    ofWord n (i :: w) = .seq (adjSwap n i) (ofWord n w) := by
  rfl

/-- Cast a `Perm` along an arity equality. -/
@[expose]
def cast {n m : ℕ} (h : n = m) (c : Perm n) : Perm m :=
  h ▸ c

end Perm

namespace PermEquiv

/-- Simplified coherence equivalence preserves the wire count. -/
theorem size_eq {n₁ n₂ : ℕ} {c₁ : Perm n₁} {c₂ : Perm n₂} (h : PermEquiv c₁ c₂) :
    n₁ = n₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq_congr _ _ ih₁ _ => exact ih₁
  | par_congr _ _ ih₁ ih₂ => omega
  | idid => rfl
  | idswap => rfl
  | seqasso => rfl
  | parasso => omega
  | inter => rfl
  | inv => rfl
  | yaba => rfl

/-- Casting a `Perm` along an arity equality preserves `PermEquiv`. -/
theorem cast_left {n m : ℕ} (h : n = m) (c : Perm n) : PermEquiv (c.cast h) c := by
  subst h; exact .refl c

/-- Derivation of $\sigma \fatsemi (\mathrm{id} \otimes \mathrm{id}) = \sigma$ from `(inv)`,
`(seqasso)`, and `(idswap)`, formalizing `main.tex:330`. -/
theorem swap_id : PermEquiv (Perm.seq Perm.swap (Perm.par Perm.id Perm.id)) Perm.swap :=
  .trans (.seq_congr (.refl _) (.symm .inv))
    (.trans (.symm (.seqasso _ _ _))
      (.trans (.seq_congr .inv (.refl _)) .idswap))

/-- Parallel composition of `idPow` circuits is equivalent to `idPow`. -/
theorem par_idPow (a b : ℕ) :
    PermEquiv (Perm.par (Perm.idPow a) (Perm.idPow b)) (Perm.idPow (a + b + 1)) := by
  induction b with
  | zero => exact .refl _
  | succ b ih =>
    have h1 : PermEquiv (Perm.par (Perm.idPow a) (Perm.par (Perm.idPow b) Perm.id))
        (Perm.par (Perm.par (Perm.idPow a) (Perm.idPow b)) Perm.id) :=
      .symm (.parasso _ _ _)
    have h2 : PermEquiv (Perm.par (Perm.par (Perm.idPow a) (Perm.idPow b)) Perm.id)
        (Perm.par (Perm.idPow (a + b + 1)) Perm.id) :=
      .par_congr ih (.refl _)
    exact .trans h1 h2

private theorem seqid_left_aux {n : ℕ} (c : Perm n) :
    ∀ (k : ℕ) (hk : n = k + 1), PermEquiv (Perm.seq (Perm.idPow k) (c.cast hk)) c := by
  induction c with
  | id =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact .idid
  | swap =>
    intro k hk
    have hk1 : k = 1 := by omega
    subst hk1
    exact .idswap
  | @seq m c₁ c₂ ih₁ _ =>
    intro k hk
    subst hk
    exact .trans (.symm (.seqasso _ _ _)) (.seq_congr (ih₁ k rfl) (.refl _))
  | @par n₁ n₂ c₁ c₂ ih₁ ih₂ =>
    intro k hk
    have h1 := c₁.pos
    have h2 := c₂.pos
    obtain ⟨k₁, rfl⟩ : ∃ k₁, n₁ = k₁ + 1 := ⟨n₁ - 1, by omega⟩
    obtain ⟨k₂, rfl⟩ : ∃ k₂, n₂ = k₂ + 1 := ⟨n₂ - 1, by omega⟩
    have hkeq : k = k₁ + k₂ + 1 := by omega
    subst hkeq
    have hpar : PermEquiv (Perm.idPow (k₁ + k₂ + 1))
        (Perm.par (Perm.idPow k₁) (Perm.idPow k₂)) :=
      .symm (par_idPow k₁ k₂)
    have hcast : PermEquiv (Perm.seq (Perm.idPow (k₁ + k₂ + 1)) ((Perm.par c₁ c₂).cast hk))
        (Perm.seq (Perm.par (Perm.idPow k₁) (Perm.idPow k₂)) (Perm.par c₁ c₂)) :=
      .seq_congr hpar (cast_left hk _)
    exact .trans hcast
      (.trans (.symm (.inter _ _ _ _)) (.par_congr (ih₁ k₁ rfl) (ih₂ k₂ rfl)))

/-- Left sequential identity law $\mathrm{id}^{\otimes (k+1)} \fatsemi C = C$ for all
$C \in \mathbf{Perm}(k + 1)$, formalizing `main.tex:327`. -/
theorem seqid_left {k : ℕ} (c : Perm (k + 1)) :
    PermEquiv (Perm.seq (Perm.idPow k) c) c :=
  seqid_left_aux c k rfl

private theorem seqid_right_aux {n : ℕ} (c : Perm n) :
    ∀ (k : ℕ) (hk : n = k + 1), PermEquiv (Perm.seq (c.cast hk) (Perm.idPow k)) c := by
  induction c with
  | id =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact .idid
  | swap =>
    intro k hk
    have hk1 : k = 1 := by omega
    subst hk1
    exact swap_id
  | @seq m c₁ c₂ _ ih₂ =>
    intro k hk
    subst hk
    exact .trans (.seqasso _ _ _) (.seq_congr (.refl _) (ih₂ k rfl))
  | @par n₁ n₂ c₁ c₂ ih₁ ih₂ =>
    intro k hk
    have h1 := c₁.pos
    have h2 := c₂.pos
    obtain ⟨k₁, rfl⟩ : ∃ k₁, n₁ = k₁ + 1 := ⟨n₁ - 1, by omega⟩
    obtain ⟨k₂, rfl⟩ : ∃ k₂, n₂ = k₂ + 1 := ⟨n₂ - 1, by omega⟩
    have hkeq : k = k₁ + k₂ + 1 := by omega
    subst hkeq
    have hpar : PermEquiv (Perm.idPow (k₁ + k₂ + 1))
        (Perm.par (Perm.idPow k₁) (Perm.idPow k₂)) :=
      .symm (par_idPow k₁ k₂)
    have hcast : PermEquiv (Perm.seq ((Perm.par c₁ c₂).cast hk) (Perm.idPow (k₁ + k₂ + 1)))
        (Perm.seq (Perm.par c₁ c₂) (Perm.par (Perm.idPow k₁) (Perm.idPow k₂))) :=
      .seq_congr (cast_left hk _) hpar
    exact .trans hcast
      (.trans (.symm (.inter _ _ _ _)) (.par_congr (ih₁ k₁ rfl) (ih₂ k₂ rfl)))

/-- Right sequential identity law $C \fatsemi \mathrm{id}^{\otimes (k+1)} = C$ for all
$C \in \mathbf{Perm}(k + 1)$, formalizing `main.tex:327`. -/
theorem seqid_right {k : ℕ} (c : Perm (k + 1)) :
    PermEquiv (Perm.seq c (Perm.idPow k)) c :=
  seqid_right_aux c k rfl

/-- Embedding `Perm.toCirc` sends every simplified coherence law to a valid Figure 2 equivalence. -/
theorem toCirc {n₁ n₂ : ℕ} {c₁ : Perm n₁} {c₂ : Perm n₂} (h : PermEquiv c₁ c₂) :
    CircEquiv (c₁.toCirc.{u}) (c₂.toCirc.{u}) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | seq_congr _ _ ih₁ ih₂ => exact .seq_congr rfl rfl ih₁ ih₂
  | par_congr _ _ ih₁ ih₂ => exact .par_congr ih₁ ih₂
  | idid => exact .seqid_left _
  | idswap =>
    exact .trans (.seq_congr rfl rfl (.sum 1 1) (.refl _)) (.seqid_left _)
  | seqasso => exact .seqasso _ _ _ rfl rfl
  | parasso => exact .parasso _ _ _
  | inter => exact .inter _ _ _ _ rfl rfl
  | inv => exact .trans (.inv 1 1) (.symm (.sum 1 1))
  | yaba =>
    have hL : CircEquiv (S := emptySignature.{u})
        (Circ.seq (Circ.par (Circ.swap 1 1) (Circ.id 1)) (Circ.swap 2 1) rfl)
        (Circ.seq (Circ.swap 2 1) (Circ.par (Circ.id 1) (Circ.swap 1 1)) rfl) :=
      .nat (Circ.swap 1 1) 1
    have hhex : CircEquiv (S := emptySignature.{u})
        (Circ.swap 2 1)
        (Circ.seq (Circ.par (Circ.id 1) (Circ.swap 1 1))
          (Circ.par (Circ.swap 1 1) (Circ.id 1)) rfl) :=
      .sym_hexagon_left emptySignature.{u} 1 1 1
    have h1 : CircEquiv (S := emptySignature.{u})
        (Circ.seq (Circ.par (Circ.swap 1 1) (Circ.id 1))
          (Circ.seq (Circ.par (Circ.id 1) (Circ.swap 1 1))
            (Circ.par (Circ.swap 1 1) (Circ.id 1)) rfl) rfl)
        (Circ.seq (Circ.par (Circ.swap 1 1) (Circ.id 1)) (Circ.swap 2 1) rfl) :=
      .seq_congr rfl rfl (.refl _) (.symm hhex)
    have h2 : CircEquiv (S := emptySignature.{u})
        (Circ.seq (Circ.swap 2 1) (Circ.par (Circ.id 1) (Circ.swap 1 1)) rfl)
        (Circ.seq
          (Circ.seq (Circ.par (Circ.id 1) (Circ.swap 1 1))
            (Circ.par (Circ.swap 1 1) (Circ.id 1)) rfl)
          (Circ.par (Circ.id 1) (Circ.swap 1 1)) rfl) :=
      .seq_congr rfl rfl hhex (.refl _)
    exact .trans h1 (.trans hL (.trans h2 (.seqasso _ _ _ rfl rfl)))

/-- Soundness of SPCE: simplified coherence equivalence preserves `Perm.toPerm`. -/
theorem toPerm_eq {n : ℕ} {c₁ c₂ : Perm n} (h : PermEquiv c₁ c₂) :
    c₁.toPerm = c₂.toPerm := by
  have hc := h.toCirc.{0}
  rw [← c₁.pcePerm_toCirc.{0}, ← c₂.pcePerm_toCirc.{0}]
  exact pcePerm_of_circEquiv hc

/-- Self-inverse Coxeter relation for `Perm.adjSwap`:
$s_i \fatsemi s_i = \mathrm{id}^{\otimes (n+1)}$. -/
theorem adjSwap_inv (n : ℕ) (i : Fin n) :
    PermEquiv (Perm.seq (Perm.adjSwap n i) (Perm.adjSwap n i)) (Perm.idPow n) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero => exact .inv
    | succ k =>
      by_cases hlast : i.val = k + 1
      · rw [Perm.adjSwap_succ_last k i hlast]
        exact .trans (.symm (.inter _ _ _ _))
          (.trans (.par_congr (seqid_left _) .inv) (par_idPow k 1))
      · rw [Perm.adjSwap_succ_ne k i hlast]
        exact .trans (.symm (.inter _ _ _ _))
          (.par_congr (ih ⟨i.val, by omega⟩) .idid)

/-- Braid Coxeter relation for `Perm.adjSwap`: $s_i s_{i+1} s_i = s_{i+1} s_i s_{i+1}$. -/
theorem adjSwap_braid (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) :
    PermEquiv
      (Perm.seq (Perm.adjSwap n i)
        (Perm.seq (Perm.adjSwap n ⟨i.val + 1, hi⟩) (Perm.adjSwap n i)))
      (Perm.seq (Perm.adjSwap n ⟨i.val + 1, hi⟩)
        (Perm.seq (Perm.adjSwap n i) (Perm.adjSwap n ⟨i.val + 1, hi⟩))) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ k =>
      by_cases hlast : i.val = k
      · cases k with
        | zero =>
          have h0 : i.val ≠ 1 := by omega
          have h1 : (⟨i.val + 1, hi⟩ : Fin 2).val = 1 := by dsimp; omega
          rw [Perm.adjSwap_succ_ne 0 i h0, Perm.adjSwap_succ_last 0 ⟨i.val + 1, hi⟩ h1]
          exact .yaba
        | succ r =>
          have h0 : i.val ≠ r + 2 := by omega
          have h1 : (⟨i.val + 1, hi⟩ : Fin (r + 3)).val = r + 2 := by dsimp; omega
          have hsub : (⟨i.val, by omega⟩ : Fin (r + 2)).val = r + 1 := by dsimp; omega
          rw [Perm.adjSwap_succ_ne (r + 1) i h0, Perm.adjSwap_succ_last (r + 1) ⟨i.val + 1, hi⟩ h1,
            Perm.adjSwap_succ_last r ⟨i.val, by omega⟩ hsub]
          let pA : Perm (r + 4) :=
            Perm.par (n₁ := r + 3) (n₂ := 1)
              (Perm.par (n₁ := r + 1) (n₂ := 2) (Perm.idPow r) Perm.swap) Perm.id
          let pB : Perm (r + 4) :=
            Perm.par (n₁ := r + 2) (n₂ := 2) (Perm.idPow (r + 1)) Perm.swap
          have ha : PermEquiv pA
              (Perm.par (n₁ := r + 1) (n₂ := 3) (Perm.idPow r) (Perm.par Perm.swap Perm.id)) :=
            .parasso _ _ _
          have hb : PermEquiv pB
              (Perm.par (n₁ := r + 1) (n₂ := 3) (Perm.idPow r) (Perm.par Perm.id Perm.swap)) :=
            .parasso _ _ _
          have hlhs : PermEquiv (Perm.seq pA (Perm.seq pB pA))
              (Perm.par (n₁ := r + 1) (n₂ := 3) (Perm.idPow r)
                (Perm.seq (n := 3) (Perm.par Perm.swap Perm.id)
                  (Perm.seq (n := 3) (Perm.par Perm.id Perm.swap) (Perm.par Perm.swap Perm.id)))) :=
            .trans (.seq_congr ha (.seq_congr hb ha))
              (.trans (.seq_congr (.refl _) (.symm (.inter _ _ _ _)))
                (.trans (.symm (.inter _ _ _ _))
                  (.par_congr
                    (.trans (.seq_congr (.refl _) (seqid_left _)) (seqid_left _)) (.refl _))))
          have hrhs : PermEquiv (Perm.seq pB (Perm.seq pA pB))
              (Perm.par (n₁ := r + 1) (n₂ := 3) (Perm.idPow r)
                (Perm.seq (n := 3) (Perm.par Perm.id Perm.swap)
                  (Perm.seq (n := 3) (Perm.par Perm.swap Perm.id) (Perm.par Perm.id Perm.swap)))) :=
            .trans (.seq_congr hb (.seq_congr ha hb))
              (.trans (.seq_congr (.refl _) (.symm (.inter _ _ _ _)))
                (.trans (.symm (.inter _ _ _ _))
                  (.par_congr
                    (.trans (.seq_congr (.refl _) (seqid_left _)) (seqid_left _)) (.refl _))))
          exact .trans hlhs (.trans (.par_congr (.refl _) .yaba) (.symm hrhs))
      · have h0 : i.val ≠ k + 1 := by omega
        have h1 : (⟨i.val + 1, hi⟩ : Fin (k + 2)).val ≠ k + 1 := by dsimp; omega
        rw [Perm.adjSwap_succ_ne k i h0, Perm.adjSwap_succ_ne k ⟨i.val + 1, hi⟩ h1]
        have hstep := ih ⟨i.val, by omega⟩ (by dsimp; omega)
        refine .trans (.seq_congr (.refl _) (.symm (.inter _ _ _ _))) ?_
        refine .trans (.symm (.inter _ _ _ _)) ?_
        refine .trans (.par_congr hstep (.trans (.seq_congr (.refl _) .idid) .idid)) ?_
        exact .trans (.par_congr (.refl _) (.symm (.trans (.seq_congr (.refl _) .idid) .idid)))
          (.trans (.inter _ _ _ _) (.seq_congr (.refl _) (.inter _ _ _ _)))

/-- Far-commutation Coxeter relation for `Perm.adjSwap`: for `i + 1 < j`, $s_i s_j = s_j s_i$. -/
theorem adjSwap_comm (n : ℕ) (i j : Fin n) (hij : i.val + 1 < j.val) :
    PermEquiv (Perm.seq (Perm.adjSwap n i) (Perm.adjSwap n j))
      (Perm.seq (Perm.adjSwap n j) (Perm.adjSwap n i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero => omega
    | succ k =>
      by_cases hj : j.val = k + 1
      · cases k with
        | zero => omega
        | succ r =>
          have hi1 : i.val ≠ r + 2 := by omega
          have hi2 : (⟨i.val, by omega⟩ : Fin (r + 2)).val ≠ r + 1 := by dsimp; omega
          rw [Perm.adjSwap_succ_last (r + 1) j hj, Perm.adjSwap_succ_ne (r + 1) i hi1,
            Perm.adjSwap_succ_ne r ⟨i.val, by omega⟩ hi2]
          let sub : Perm (r + 2) := Perm.adjSwap (r + 1) ⟨i.val, by omega⟩
          let lhsP : Perm (r + 4) :=
            Perm.par (n₁ := r + 3) (n₂ := 1) (Perm.par (n₁ := r + 2) (n₂ := 1) sub Perm.id) Perm.id
          let rhsP : Perm (r + 4) :=
            Perm.par (n₁ := r + 2) (n₂ := 2) (Perm.idPow (r + 1)) Perm.swap
          have ha : PermEquiv lhsP
              (Perm.par (n₁ := r + 2) (n₂ := 2) sub (Perm.par Perm.id Perm.id)) :=
            .parasso _ _ _
          have hL : PermEquiv (Perm.seq lhsP rhsP)
              (Perm.par (n₁ := r + 2) (n₂ := 2) sub Perm.swap) :=
            .trans (.seq_congr ha (.refl _))
              (.trans (.symm (.inter _ _ _ _)) (.par_congr (seqid_right _) .idswap))
          have hR : PermEquiv (Perm.seq rhsP lhsP)
              (Perm.par (n₁ := r + 2) (n₂ := 2) sub Perm.swap) :=
            .trans (.seq_congr (.refl _) ha)
              (.trans (.symm (.inter _ _ _ _)) (.par_congr (seqid_left _) swap_id))
          exact .trans hL (.symm hR)
      · have hi : i.val ≠ k + 1 := by omega
        rw [Perm.adjSwap_succ_ne k i hi, Perm.adjSwap_succ_ne k j hj]
        have hstep := ih ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
        exact .trans (.symm (.inter _ _ _ _))
          (.trans (.par_congr hstep (.refl _)) (.inter _ _ _ _))

/-- Word concatenation corresponds to sequential composition of `Perm.ofWord`. -/
theorem ofWord_append (n : ℕ) (w₁ w₂ : List (Fin n)) :
    PermEquiv (Perm.seq (Perm.ofWord n w₁) (Perm.ofWord n w₂)) (Perm.ofWord n (w₁ ++ w₂)) := by
  induction w₁ with
  | nil => exact seqid_left _
  | cons i w₁ ih =>
    exact .trans (.seqasso _ _ _) (.seq_congr (.refl _) ih)

private theorem adjSwap_eq_of_eq {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (i₁ : Fin n₁) (i₂ : Fin n₂) (hi : i₁.val = i₂.val) :
    PermEquiv (Perm.adjSwap n₁ i₁) (Perm.adjSwap n₂ i₂) := by
  subst hn
  have : i₁ = i₂ := Fin.ext hi
  subst this
  exact .refl _

private theorem par_adjSwap_idPow (a b : ℕ) (i : Fin a) :
    PermEquiv (Perm.par (Perm.adjSwap a i) (Perm.idPow b))
      (Perm.adjSwap (a + b + 1) ⟨i.val, by omega⟩) := by
  induction b with
  | zero =>
    cases a with
    | zero => exact Fin.elim0 i
    | succ k =>
      have hne : (⟨i.val, by omega⟩ : Fin (k + 2)).val ≠ k + 1 := by dsimp; omega
      change PermEquiv (Perm.par (Perm.adjSwap (k + 1) i) Perm.id)
        (Perm.adjSwap (k + 2) ⟨i.val, by omega⟩)
      rw [Perm.adjSwap_succ_ne k ⟨i.val, by omega⟩ hne]
      exact .refl _
  | succ b ih =>
    have h1 : PermEquiv (Perm.par (Perm.adjSwap a i) (Perm.par (Perm.idPow b) Perm.id))
        (Perm.par (Perm.par (Perm.adjSwap a i) (Perm.idPow b)) Perm.id) :=
      .symm (.parasso _ _ _)
    have h2 : PermEquiv (Perm.par (Perm.par (Perm.adjSwap a i) (Perm.idPow b)) Perm.id)
        (Perm.par (Perm.adjSwap (a + b + 1) ⟨i.val, by omega⟩) Perm.id) :=
      .par_congr ih (.refl _)
    have hne : (⟨i.val, by omega⟩ : Fin ((a + b) + 2)).val ≠ (a + b) + 1 := by dsimp; omega
    have h3 : Perm.adjSwap ((a + b) + 2) ⟨i.val, by omega⟩ =
        Perm.par (Perm.adjSwap (a + b + 1) ⟨i.val, by omega⟩) Perm.id :=
      Perm.adjSwap_succ_ne (a + b) ⟨i.val, by omega⟩ hne
    have hcast : PermEquiv
        (Perm.adjSwap ((a + b) + 2) ⟨i.val, by omega⟩)
        (Perm.adjSwap (a + (b + 1) + 1) ⟨i.val, by omega⟩) :=
      adjSwap_eq_of_eq (by omega) _ _ rfl
    exact .trans h1 (.trans h2 (.trans (h3 ▸ .refl _) hcast))

private theorem par_idPow_adjSwap (a b : ℕ) (i : Fin b) :
    PermEquiv (Perm.par (Perm.idPow a) (Perm.adjSwap b i))
      (Perm.adjSwap (a + b + 1) ⟨a + 1 + i.val, by omega⟩) := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero =>
      have hlast : (⟨a + 1 + i.val, by omega⟩ : Fin (a + 2)).val = a + 1 := by dsimp; omega
      change PermEquiv (Perm.par (n₁ := a + 1) (n₂ := 2) (Perm.idPow a) Perm.swap)
        (Perm.adjSwap (a + 2) ⟨a + 1 + i.val, by omega⟩)
      rw [Perm.adjSwap_succ_last a ⟨a + 1 + i.val, by omega⟩ hlast]
      exact .refl _
    | succ k =>
      by_cases hlast : i.val = k + 1
      · rw [Perm.adjSwap_succ_last k i hlast]
        have h1 : PermEquiv
            (Perm.par (n₁ := a + 1) (n₂ := k + 3) (Perm.idPow a)
              (Perm.par (n₁ := k + 1) (n₂ := 2) (Perm.idPow k) Perm.swap))
            (Perm.par (n₁ := (a + 1) + (k + 1)) (n₂ := 2)
              (Perm.par (n₁ := a + 1) (n₂ := k + 1) (Perm.idPow a) (Perm.idPow k)) Perm.swap) :=
          .symm (.parasso _ _ _)
        have h2 : PermEquiv
            (Perm.par (n₁ := (a + 1) + (k + 1)) (n₂ := 2)
              (Perm.par (n₁ := a + 1) (n₂ := k + 1) (Perm.idPow a) (Perm.idPow k)) Perm.swap)
            (Perm.par (n₁ := a + k + 2) (n₂ := 2) (Perm.idPow (a + k + 1)) Perm.swap) :=
          .par_congr (par_idPow a k) (.refl _)
        have hlast' : (⟨a + 1 + i.val, by omega⟩ : Fin ((a + k + 1) + 2)).val =
            (a + k + 1) + 1 := by
          dsimp; omega
        have h3 : Perm.adjSwap ((a + k + 1) + 2) ⟨a + 1 + i.val, by omega⟩ =
            Perm.par (n₁ := a + k + 2) (n₂ := 2) (Perm.idPow (a + k + 1)) Perm.swap :=
          Perm.adjSwap_succ_last (a + k + 1) ⟨a + 1 + i.val, by omega⟩ hlast'
        have hcast : PermEquiv
            (Perm.adjSwap ((a + k + 1) + 2) ⟨a + 1 + i.val, by omega⟩)
            (Perm.adjSwap (a + (k + 2) + 1) ⟨a + 1 + i.val, by omega⟩) :=
          adjSwap_eq_of_eq (by omega) _ _ rfl
        exact .trans h1 (.trans h2 (.trans (h3 ▸ .refl _) hcast))
      · rw [Perm.adjSwap_succ_ne k i hlast]
        have h1 : PermEquiv
            (Perm.par (Perm.idPow a) (Perm.par (Perm.adjSwap (k + 1) ⟨i.val, by omega⟩) Perm.id))
            (Perm.par (Perm.par (Perm.idPow a) (Perm.adjSwap (k + 1) ⟨i.val, by omega⟩)) Perm.id) :=
          .symm (.parasso _ _ _)
        have h2 : PermEquiv
            (Perm.par (Perm.par (Perm.idPow a) (Perm.adjSwap (k + 1) ⟨i.val, by omega⟩)) Perm.id)
            (Perm.par (Perm.adjSwap (a + (k + 1) + 1) ⟨a + 1 + i.val, by omega⟩) Perm.id) :=
          .par_congr (ih ⟨i.val, by omega⟩) (.refl _)
        have hne : (⟨a + 1 + i.val, by omega⟩ : Fin ((a + (k + 1)) + 2)).val ≠
            (a + (k + 1)) + 1 := by
          dsimp; omega
        have h3 : Perm.adjSwap ((a + (k + 1)) + 2) ⟨a + 1 + i.val, by omega⟩ =
            Perm.par (Perm.adjSwap (a + (k + 1) + 1) ⟨a + 1 + i.val, by omega⟩) Perm.id :=
          Perm.adjSwap_succ_ne (a + (k + 1)) ⟨a + 1 + i.val, by omega⟩ hne
        have hcast : PermEquiv
            (Perm.adjSwap ((a + (k + 1)) + 2) ⟨a + 1 + i.val, by omega⟩)
            (Perm.adjSwap (a + (k + 2) + 1) ⟨a + 1 + i.val, by omega⟩) :=
          adjSwap_eq_of_eq (by omega) _ _ rfl
        exact .trans h1 (.trans h2 (.trans (h3 ▸ .refl _) hcast))

private theorem par_ofWord_idPow (a b : ℕ) (w : List (Fin a)) :
    PermEquiv (Perm.par (Perm.ofWord a w) (Perm.idPow b))
      (Perm.ofWord (a + b + 1) (w.map fun i ↦ ⟨i.val, by omega⟩)) := by
  induction w with
  | nil => exact par_idPow a b
  | cons i w ih =>
    simp only [Perm.ofWord, List.map_cons]
    exact .trans (.par_congr (.refl _) (.symm (seqid_left _)))
      (.trans (.inter _ _ _ _) (.seq_congr (par_adjSwap_idPow a b i) ih))

private theorem par_idPow_ofWord (a b : ℕ) (w : List (Fin b)) :
    PermEquiv (Perm.par (Perm.idPow a) (Perm.ofWord b w))
      (Perm.ofWord (a + b + 1) (w.map fun i ↦ ⟨a + 1 + i.val, by omega⟩)) := by
  induction w with
  | nil => exact par_idPow a b
  | cons i w ih =>
    simp only [Perm.ofWord, List.map_cons]
    exact .trans (.par_congr (.symm (seqid_left _)) (.refl _))
      (.trans (.inter _ _ _ _) (.seq_congr (par_idPow_adjSwap a b i) ih))

private theorem exists_word_aux {m : ℕ} (c : Perm m) :
    ∀ (n : ℕ), m = n + 1 → ∃ w : List (Fin n), PermEquiv c (Perm.ofWord n w) := by
  induction c with
  | id =>
    intro n hm
    have hn : n = 0 := by omega
    subst hn
    exact ⟨[], .refl _⟩
  | swap =>
    intro n hm
    have hn : n = 1 := by omega
    subst hn
    exact ⟨[⟨0, by omega⟩], .symm (seqid_right _)⟩
  | @seq k c₁ c₂ ih₁ ih₂ =>
    intro n hm
    subst hm
    obtain ⟨w₁, h₁⟩ := ih₁ n rfl
    obtain ⟨w₂, h₂⟩ := ih₂ n rfl
    exact ⟨w₁ ++ w₂, .trans (.seq_congr h₁ h₂) (ofWord_append n w₁ w₂)⟩
  | @par n₁ n₂ c₁ c₂ ih₁ ih₂ =>
    intro n hm
    have hp₁ := c₁.pos
    have hp₂ := c₂.pos
    obtain ⟨a, rfl⟩ : ∃ a, n₁ = a + 1 := ⟨n₁ - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n₂ = b + 1 := ⟨n₂ - 1, by omega⟩
    have hn : n = a + b + 1 := by omega
    subst hn
    obtain ⟨w₁, h₁⟩ := ih₁ a rfl
    obtain ⟨w₂, h₂⟩ := ih₂ b rfl
    let w₁' : List (Fin (a + b + 1)) := w₁.map fun i ↦ ⟨i.val, by omega⟩
    let w₂' : List (Fin (a + b + 1)) := w₂.map fun i ↦ ⟨a + 1 + i.val, by omega⟩
    refine ⟨w₁' ++ w₂', ?_⟩
    have hsplit : PermEquiv (Perm.par c₁ c₂)
        (Perm.seq (Perm.par c₁ (Perm.idPow b)) (Perm.par (Perm.idPow a) c₂)) :=
      .trans (.par_congr (.symm (seqid_right c₁)) (.symm (seqid_left c₂))) (.inter _ _ _ _)
    exact .trans hsplit
      (.trans (.seq_congr (.trans (.par_congr h₁ (.refl _)) (par_ofWord_idPow a b w₁))
        (.trans (.par_congr (.refl _) h₂) (par_idPow_ofWord a b w₂)))
        (ofWord_append _ w₁' w₂'))

/-- Every simplified permutation circuit $C \in \mathbf{Perm}(n + 1)$ is equivalent modulo
Figure 3 coherence to a sequential product of adjacent swaps `Perm.ofWord n w`. -/
theorem exists_word {n : ℕ} (c : Perm (n + 1)) :
    ∃ w : List (Fin n), PermEquiv c (Perm.ofWord n w) :=
  exists_word_aux c n rfl

end PermEquiv

end Papers.arxiv_2608_27087

end
