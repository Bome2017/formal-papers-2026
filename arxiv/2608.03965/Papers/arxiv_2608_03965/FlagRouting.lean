module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Cames van Batenburg and Samuel Korsky,
   "Asymptotically attaining the Moore bound", arXiv:2608.03965 (v1),
   https://arxiv.org/abs/2608.03965. Original paper copyright (c) 2026 Wouter Cames van Batenburg
   and Samuel Korsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag

/-!
# Alternating Routes Between Complete Flags and Halved Subflag Compatibility

This module formalizes Section 2 ("Alternating routes between complete flags") of Wouter Cames van
Batenburg and Samuel Korsky, *Asymptotically attaining the Moore bound* (`arXiv:2608.03965v1`).

Given a complete flag $F = (0 = F_0 < F_1 < \dots < F_t = V)$ in a $t$-dimensional vector space
$V$ over a division ring $K$, we extract its odd-rank partial subflag $F_{\mathrm{odd}}$ and
even-rank partial subflag $F_{\mathrm{even}}$, characterize compatible pairs
$(F_{\mathrm{odd}}, F_{\mathrm{even}}) \in \mathcal{P}_{\mathrm{odd}}(V) \times
\mathcal{P}_{\mathrm{even}}(V)$ via rank interleaving, prove that every compatible pair determines a
unique complete flag, and establish functoriality and linear-equivalence transitivity on
$\mathcal{P}_{\mathrm{odd}}(V)$ and $\mathcal{P}_{\mathrm{even}}(V)$.

We then prove that any two complete flags in $V$ are induced by two orderings of a common basis of
$V$, prove via the $0$-$1$ principle that odd-even transposition sort sorts every tuple of length
$t$ in $t$ alternating rounds, and deduce the alternating flag-routing lemma: any two complete flags
$F, F'$ are joined by a sequence $F = G^0, G^1, \dots, G^t = F'$ of complete flags in which
odd-numbered steps modify only odd-rank subspaces and even-numbered steps modify only even-rank
subspaces.

## Main declarations

- `Module.oddRankProfile`, `Module.oddRankIndex`, `Module.evenRankProfile`,
  `Module.evenRankIndex`: dimension profiles and strictly monotone index embeddings of odd and even
  intermediate ranks in `{0, …, t}`.
- `Module.CompleteFlag.oddSubflag`, `Module.CompleteFlag.evenSubflag`: odd-rank and even-rank
  partial subflags $F_{\mathrm{odd}}$ and $F_{\mathrm{even}}$ of a complete flag $F$.
- `Module.oddSubflagSet`, `Module.OddSubflag`, `Module.evenSubflagSet`, `Module.EvenSubflag`,
  `Module.oddSubflagSet_eq_univ`, `Module.evenSubflagSet_eq_univ`,
  `Module.oddSubflagEquivPartialFlag`, `Module.evenSubflagEquivPartialFlag`: sets and subtypes
  $\mathcal{P}_{\mathrm{odd}}(V)$ and $\mathcal{P}_{\mathrm{even}}(V)$ and their identification with
  all partial flags of the corresponding rank profiles when $\dim_K V = t$.
- `Module.interleaveSubflags`, `Module.SubflagCompatible`,
  `Module.CompleteFlag.subflagCompatible`, `Module.subflagCompatible_iff_exists_completeFlag`,
  `Module.existsUnique_completeFlag_of_subflagCompatible`: rank interleaving and unique complete
  flag reconstruction for compatible subflag pairs.
- `Module.PartialFlag.mapEquiv`, `Module.OddSubflag.mapEquiv`, `Module.EvenSubflag.mapEquiv`,
  `Module.subflagCompatible_mapEquiv_iff`, `Module.OddSubflag.exists_linearEquiv_eq`,
  `Module.EvenSubflag.exists_linearEquiv_eq`: pushforward along $K$-linear equivalences and
  transitive $\mathrm{GL}_K(V)$-action on odd-rank and even-rank partial flags.
- `Module.CompleteFlag.exists_common_basis`: existence of a common ordered basis inducing any two
  complete flags up to a coordinate permutation.
- `Module.oddEvenStep`, `Module.oddEvenRun`, `Module.oddEvenSort`, `Module.monotone_oddEvenSort`:
  odd-even transposition sorting in $t$ alternating rounds.
- `Module.CompleteFlag.exists_alternating_route`,
  `Module.CompleteFlag.exists_alternating_subflag_route`: alternating $t$-step routes between any
  two complete flags.

## Source correspondence

- `arXiv:2608.03965v1`, Section 2 (lines 184–186, 232–240):
  `Module.CompleteFlag.oddSubflag`, `Module.CompleteFlag.evenSubflag`,
  `Module.OddSubflag`, `Module.EvenSubflag`, `Module.SubflagCompatible`,
  `Module.subflagCompatible_iff_exists_completeFlag`,
  `Module.existsUnique_completeFlag_of_subflagCompatible`,
  `Module.EvenSubflag.exists_linearEquiv_eq`
- `arXiv:2608.03965v1`, Section 2, `\label{lem:routing}` (lines 187–191, 220–230):
  `Module.CompleteFlag.exists_common_basis`, `Module.monotone_oddEvenSort`,
  `Module.CompleteFlag.exists_alternating_route`,
  `Module.CompleteFlag.exists_alternating_subflag_route`
-/

@[expose] public section

namespace Papers.arxiv_2608_03965

namespace Module

open _root_.Module

/-! ### Odd-rank and even-rank profiles and index maps -/

/-- Dimension profile $j \mapsto 2j + 1$ of the $\lfloor t / 2 \rfloor$ odd ranks strictly between
$0$ and $t$. -/
def oddRankProfile (t : ℕ) : Fin (t / 2) → ℕ := fun j ↦ 2 * j.val + 1

/-- Definitional unfolding of `Module.oddRankProfile`. -/
theorem oddRankProfile_def (t : ℕ) : oddRankProfile t = fun j ↦ 2 * j.val + 1 := rfl

/-- Evaluation of `Module.oddRankProfile` at $j$. -/
@[simp, grind =]
theorem oddRankProfile_apply (t : ℕ) (j : Fin (t / 2)) : oddRankProfile t j = 2 * j.val + 1 := rfl

/-- Order embedding $j \mapsto 2j + 1$ of odd intermediate indices into $\mathrm{Fin}(t + 1)$. -/
def oddRankIndex (t : ℕ) : Fin (t / 2) → Fin (t + 1) := fun j ↦ ⟨2 * j.val + 1, by omega⟩

/-- Definitional unfolding of `Module.oddRankIndex`. -/
theorem oddRankIndex_def (t : ℕ) : oddRankIndex t = fun j ↦ ⟨2 * j.val + 1, by omega⟩ := rfl

/-- Underlying natural number value of `Module.oddRankIndex t j`. -/
@[simp, grind =]
theorem val_oddRankIndex (t : ℕ) (j : Fin (t / 2)) : (oddRankIndex t j).val = 2 * j.val + 1 := rfl

/-- `Module.oddRankIndex t` is strictly monotone. -/
theorem strictMono_oddRankIndex (t : ℕ) : StrictMono (oddRankIndex t) := fun _ _ hij ↦ by
  rw [Fin.lt_def] at hij ⊢; simp only [val_oddRankIndex]; omega

/-- Dimension profile $j \mapsto 2(j + 1)$ of the $\lfloor (t - 1) / 2 \rfloor$ positive even ranks
strictly below $t$. -/
def evenRankProfile (t : ℕ) : Fin ((t - 1) / 2) → ℕ := fun j ↦ 2 * (j.val + 1)

/-- Definitional unfolding of `Module.evenRankProfile`. -/
theorem evenRankProfile_def (t : ℕ) : evenRankProfile t = fun j ↦ 2 * (j.val + 1) := rfl

/-- Evaluation of `Module.evenRankProfile` at $j$. -/
@[simp, grind =]
theorem evenRankProfile_apply (t : ℕ) (j : Fin ((t - 1) / 2)) :
    evenRankProfile t j = 2 * (j.val + 1) := rfl

/-- Order embedding $j \mapsto 2(j + 1)$ of positive even intermediate indices into
$\mathrm{Fin}(t + 1)$. -/
def evenRankIndex (t : ℕ) : Fin ((t - 1) / 2) → Fin (t + 1) :=
  fun j ↦ ⟨2 * (j.val + 1), by omega⟩

/-- Definitional unfolding of `Module.evenRankIndex`. -/
theorem evenRankIndex_def (t : ℕ) :
    evenRankIndex t = fun j ↦ ⟨2 * (j.val + 1), by omega⟩ := rfl

/-- Underlying natural number value of `Module.evenRankIndex t j`. -/
@[simp, grind =]
theorem val_evenRankIndex (t : ℕ) (j : Fin ((t - 1) / 2)) :
    (evenRankIndex t j).val = 2 * (j.val + 1) := rfl

/-- `Module.evenRankIndex t` is strictly monotone. -/
theorem strictMono_evenRankIndex (t : ℕ) : StrictMono (evenRankIndex t) := fun _ _ hij ↦ by
  rw [Fin.lt_def] at hij ⊢; simp only [val_evenRankIndex]; omega

/-! ### Pushforward of partial flags and odd/even subflags -/

section PartialFlagMapEquiv

variable {K : Type*} [DivisionRing K] {r : ℕ} {d : Fin r → ℕ}
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

namespace PartialFlag

/-- A $K$-linear equivalence $e : V \simeq_K W$ induces a bijection on partial flags of profile $d$
by pushing forward each subspace. -/
def mapEquiv (e : V ≃ₗ[K] W) : PartialFlag K d V ≃ PartialFlag K d W where
  toFun P :=
    { subspace := fun j ↦ (P.subspace j).map e.toLinearMap
      finiteDimensional := have := P.finiteDimensional; Module.Finite.equiv e
      mono := fun _ _ hij ↦ Submodule.map_mono (P.mono hij)
      finrank_subspace := fun j ↦
        (e.finrank_map_eq (P.subspace j)).trans (P.finrank_subspace j) }
  invFun P :=
    { subspace := fun j ↦ (P.subspace j).map e.symm.toLinearMap
      finiteDimensional := have := P.finiteDimensional; Module.Finite.equiv e.symm
      mono := fun _ _ hij ↦ Submodule.map_mono (P.mono hij)
      finrank_subspace := fun j ↦
        (e.symm.finrank_map_eq (P.subspace j)).trans (P.finrank_subspace j) }
  left_inv P := by ext j x; simp [Submodule.map_equiv_eq_comap_symm]
  right_inv P := by ext j x; simp [Submodule.map_equiv_eq_comap_symm]

/-- Pushing forward a partial flag along `e` maps each subspace by `e.toLinearMap`. -/
@[simp, grind =]
theorem mapEquiv_subspace (e : V ≃ₗ[K] W) (P : PartialFlag K d V) (j : Fin r) :
    (mapEquiv e P).subspace j = (P.subspace j).map e.toLinearMap := rfl

/-- The inverse of `Module.PartialFlag.mapEquiv e` is `Module.PartialFlag.mapEquiv e.symm`. -/
@[simp]
theorem mapEquiv_symm (e : V ≃ₗ[K] W) :
    (mapEquiv e : PartialFlag K d V ≃ PartialFlag K d W).symm = mapEquiv e.symm := rfl

/-- The identity $K$-linear equivalence acts as the identity on partial flags. -/
@[simp]
theorem mapEquiv_refl : mapEquiv (LinearEquiv.refl K V) = Equiv.refl (PartialFlag K d V) := by
  ext P j x; simp

/-- Functoriality of `Module.PartialFlag.mapEquiv` under composition of $K$-linear equivalences. -/
@[simp]
theorem mapEquiv_trans {U : Type*} [AddCommGroup U] [Module K U]
    (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] U) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁ : PartialFlag K d V ≃ _).trans (mapEquiv e₂) := by
  ext P j x; simp

end PartialFlag

end PartialFlagMapEquiv

section Subflags

variable {K : Type*} [DivisionRing K] {t : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

namespace CompleteFlag

/-- The odd-rank partial subflag $F_{\mathrm{odd}} = (F_{2j+1})_{0 \le j < \lfloor t / 2 \rfloor}$
of a complete flag $F \in \mathrm{Fl}_t(V)$. -/
def oddSubflag (F : CompleteFlag K t V) : PartialFlag K (oddRankProfile t) V :=
  F.forgetToPartialFlag (strictMono_oddRankIndex t).monotone

/-- Definitional unfolding of `Module.CompleteFlag.oddSubflag`. -/
theorem oddSubflag_def (F : CompleteFlag K t V) :
    oddSubflag F = F.forgetToPartialFlag (strictMono_oddRankIndex t).monotone := rfl

/-- The $j$-th subspace of `oddSubflag F` is `F.subspace (oddRankIndex t j)`. -/
@[simp, grind =]
theorem oddSubflag_subspace (F : CompleteFlag K t V) (j : Fin (t / 2)) :
    (oddSubflag F).subspace j = F.subspace (oddRankIndex t j) :=
  F.forgetToPartialFlag_subspace (strictMono_oddRankIndex t).monotone j

/-- The even-rank partial subflag
$F_{\mathrm{even}} = (F_{2(j+1)})_{0 \le j < \lfloor (t - 1) / 2 \rfloor}$ of a complete flag
$F \in \mathrm{Fl}_t(V)$. -/
def evenSubflag (F : CompleteFlag K t V) : PartialFlag K (evenRankProfile t) V :=
  F.forgetToPartialFlag (strictMono_evenRankIndex t).monotone

/-- Definitional unfolding of `Module.CompleteFlag.evenSubflag`. -/
theorem evenSubflag_def (F : CompleteFlag K t V) :
    evenSubflag F = F.forgetToPartialFlag (strictMono_evenRankIndex t).monotone := rfl

/-- The $j$-th subspace of `evenSubflag F` is `F.subspace (evenRankIndex t j)`. -/
@[simp, grind =]
theorem evenSubflag_subspace (F : CompleteFlag K t V) (j : Fin ((t - 1) / 2)) :
    (evenSubflag F).subspace j = F.subspace (evenRankIndex t j) :=
  F.forgetToPartialFlag_subspace (strictMono_evenRankIndex t).monotone j

/-- `Module.CompleteFlag.oddSubflag` commutes with `mapEquiv`. -/
@[simp]
theorem oddSubflag_mapEquiv {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (F : CompleteFlag K t V) :
    oddSubflag (CompleteFlag.mapEquiv e F) = PartialFlag.mapEquiv e (oddSubflag F) := by
  ext j x; simp

/-- `Module.CompleteFlag.evenSubflag` commutes with `mapEquiv`. -/
@[simp]
theorem evenSubflag_mapEquiv {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (F : CompleteFlag K t V) :
    evenSubflag (CompleteFlag.mapEquiv e F) = PartialFlag.mapEquiv e (evenSubflag F) := by
  ext j x; simp

end CompleteFlag

end Subflags

/-- The set $\mathcal{P}_{\mathrm{odd}}(V) = \{F_{\mathrm{odd}} : F \in \mathcal{F}(V)\}$ of
odd-rank partial subflags induced by complete flags of length $t$ in $V$. -/
def oddSubflagSet (K : Type*) [DivisionRing K] (t : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] : Set (PartialFlag K (oddRankProfile t) V) :=
  Set.range (CompleteFlag.oddSubflag (K := K) (t := t) (V := V))

/-- Definitional unfolding of `Module.oddSubflagSet`. -/
theorem oddSubflagSet_def (K : Type*) [DivisionRing K] (t : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] :
    oddSubflagSet K t V = Set.range (CompleteFlag.oddSubflag (K := K) (t := t) (V := V)) := rfl

/-- Membership characterization for `Module.oddSubflagSet`. -/
@[simp, grind =]
theorem mem_oddSubflagSet_iff {K : Type*} [DivisionRing K] {t : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] {Q : PartialFlag K (oddRankProfile t) V} :
    Q ∈ oddSubflagSet K t V ↔ ∃ F : CompleteFlag K t V, CompleteFlag.oddSubflag F = Q := Iff.rfl

/-- Type $\mathcal{P}_{\mathrm{odd}}(V)$ of odd-rank partial subflags of complete flags of length
$t$ in $V$. -/
abbrev OddSubflag (K : Type*) [DivisionRing K] (t : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] :=
  ↥(oddSubflagSet K t V)

/-- The set $\mathcal{P}_{\mathrm{even}}(V) = \{F_{\mathrm{even}} : F \in \mathcal{F}(V)\}$ of
even-rank partial subflags induced by complete flags of length $t$ in $V$. -/
def evenSubflagSet (K : Type*) [DivisionRing K] (t : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] : Set (PartialFlag K (evenRankProfile t) V) :=
  Set.range (CompleteFlag.evenSubflag (K := K) (t := t) (V := V))

/-- Definitional unfolding of `Module.evenSubflagSet`. -/
theorem evenSubflagSet_def (K : Type*) [DivisionRing K] (t : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] :
    evenSubflagSet K t V = Set.range (CompleteFlag.evenSubflag (K := K) (t := t) (V := V)) := rfl

/-- Membership characterization for `Module.evenSubflagSet`. -/
@[simp, grind =]
theorem mem_evenSubflagSet_iff {K : Type*} [DivisionRing K] {t : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] {P : PartialFlag K (evenRankProfile t) V} :
    P ∈ evenSubflagSet K t V ↔ ∃ F : CompleteFlag K t V, CompleteFlag.evenSubflag F = P := Iff.rfl

/-- Type $\mathcal{P}_{\mathrm{even}}(V)$ of even-rank partial subflags of complete flags of length
$t$ in $V$. -/
abbrev EvenSubflag (K : Type*) [DivisionRing K] (t : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] :=
  ↥(evenSubflagSet K t V)

/-! ### Extension of partial flags to complete flags -/

section ExtendPartialFlag

variable {K : Type*} [DivisionRing K]

private theorem finrank_comap_mkQ {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W : Submodule K V) (U : Submodule K (V ⧸ W)) :
    Module.finrank K ↥(U.comap W.mkQ) = Module.finrank K U + Module.finrank K W := by
  let f : ↥(U.comap W.mkQ) →ₗ[K] V ⧸ W := W.mkQ.domRestrict (U.comap W.mkQ)
  have hNull := LinearMap.finrank_range_add_finrank_ker f
  have hRange : LinearMap.range f = U := by
    refine le_antisymm ?_ fun q hq ↦ ?_
    · rintro _ ⟨x, rfl⟩; exact x.2
    · obtain ⟨v, rfl⟩ := W.mkQ_surjective q; exact ⟨⟨v, hq⟩, rfl⟩
  have hW : W ≤ U.comap W.mkQ := fun w hw ↦ by
    have hw0 : W.mkQ w = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    rw [Submodule.mem_comap, hw0]; exact U.zero_mem
  have hKerMap : (LinearMap.ker f).map (U.comap W.mkQ).subtype = W := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, f,
      LinearMap.domRestrict_apply, ← LinearMap.mem_ker (f := W.mkQ), Submodule.ker_mkQ]
    exact ⟨fun ⟨_, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨⟨v, hW hv⟩, hv, rfl⟩⟩
  have hKerDim : Module.finrank K ↥(LinearMap.ker f) = Module.finrank K W := by
    have heq := ((LinearMap.ker f).equivMapOfInjective _ (Submodule.injective_subtype _)).finrank_eq
    rw [hKerMap] at heq
    exact heq
  rw [hRange, hKerDim] at hNull
  exact hNull.symm

private def spliceCompleteFlags {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {t m : ℕ} (hm : m ≤ t) (hV : Module.finrank K V = t)
    (W : Submodule K V) (hW : Module.finrank K W = m)
    (FW : CompleteFlag K m W) (FQ : CompleteFlag K (t - m) (V ⧸ W)) :
    CompleteFlag K t V where
  subspace i :=
    if hi : i.val ≤ m then (FW.subspace ⟨i.val, Nat.lt_succ_of_le hi⟩).map W.subtype
    else (FQ.subspace ⟨i.val - m, by omega⟩).comap W.mkQ
  subspace_zero := by simp
  subspace_last := by
    dsimp only [Fin.val_last]
    split_ifs with htm
    · have hmt : m = t := Nat.le_antisymm hm htm
      subst hmt
      have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [hlast, FW.subspace_last, Submodule.map_top, Submodule.range_subtype]
      exact Submodule.eq_top_of_finrank_eq (hW.trans hV.symm)
    · have hlast : (⟨t - m, by omega⟩ : Fin (t - m + 1)) = Fin.last (t - m) := rfl
      rw [hlast, FQ.subspace_last, Submodule.comap_top]
  mono i j hij := by
    have hij' : i.val ≤ j.val := hij
    dsimp only
    split_ifs with hi hj hj
    · exact Submodule.map_mono (FW.mono (show (⟨i.val, _⟩ : Fin (m + 1)) ≤ ⟨j.val, _⟩ from hij'))
    · refine le_trans (Submodule.map_subtype_le W _) fun w hw ↦ ?_
      have hw0 : W.mkQ w = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
      rw [Submodule.mem_comap, hw0]; exact Submodule.zero_mem _
    · omega
    · exact Submodule.comap_mono (FQ.mono (show (⟨i.val - m, _⟩ : Fin (t - m + 1)) ≤
        ⟨j.val - m, _⟩ by simp [Fin.le_iff_val_le_val]; omega))
  finrank_subspace i := by
    by_cases hi : i.val ≤ m
    · rw [dite_eq_left hi, ← ((FW.subspace ⟨i.val, _⟩).equivMapOfInjective W.subtype
        W.injective_subtype).finrank_eq, FW.finrank_subspace]
    · rw [dite_eq_right hi, finrank_comap_mkQ, FQ.finrank_subspace, hW]; simp only; omega

private theorem exists_completeFlag_forgetToPartialFlag :
    ∀ {r : ℕ} {t : ℕ} {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (_hV : Module.finrank K V = t) {ι : Fin r → Fin (t + 1)} (hι : Monotone ι)
      (P : PartialFlag K (fun j ↦ (ι j).val) V),
      ∃ F : CompleteFlag K t V, F.forgetToPartialFlag hι = P
  | 0, _, V, _, _, _, hV, _, _, _ =>
    ⟨CompleteFlag.ofBasis (Module.finBasisOfFinrankEq K V hV),
      PartialFlag.ext (funext fun j ↦ j.elim0)⟩
  | r + 1, t, V, _, _, _, hV, ι, hι, P => by
    let W : Submodule K V := P.subspace (Fin.last r)
    let m : ℕ := (ι (Fin.last r)).val
    have hm : m ≤ t := Nat.le_of_lt_succ (ι (Fin.last r)).isLt
    have hW : Module.finrank K W = m := P.finrank_subspace (Fin.last r)
    let ιW : Fin r → Fin (m + 1) :=
      fun j ↦ ⟨(ι j.castSucc).val, Nat.lt_succ_of_le (hι (Fin.le_last j.castSucc))⟩
    have hιW : Monotone ιW := fun _ _ hij ↦ hι (Fin.castSucc_le_castSucc_iff.mpr hij)
    let PW : PartialFlag K (fun j ↦ (ιW j).val) W :=
      { subspace := fun j ↦ (P.subspace j.castSucc).comap W.subtype
        finiteDimensional := inferInstance
        mono := fun _ _ hij ↦
          Submodule.comap_mono (P.mono (Fin.castSucc_le_castSucc_iff.mpr hij))
        finrank_subspace := fun j ↦ by
          have hle : P.subspace j.castSucc ≤ W := P.mono (Fin.le_last j.castSucc)
          have hmap : ((P.subspace j.castSucc).comap W.subtype).map W.subtype =
              P.subspace j.castSucc := by
            rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
          have heq := (((P.subspace j.castSucc).comap W.subtype).equivMapOfInjective
            W.subtype W.injective_subtype).finrank_eq
          rwa [hmap, P.finrank_subspace] at heq }
    obtain ⟨FW, hFW⟩ := exists_completeFlag_forgetToPartialFlag hW hιW PW
    have hVQ : Module.finrank K (V ⧸ W) = t - m := by
      have hsum := W.finrank_quotient_add_finrank; rw [hW, hV] at hsum; omega
    let FQ := CompleteFlag.ofBasis (Module.finBasisOfFinrankEq K (V ⧸ W) hVQ)
    refine ⟨spliceCompleteFlags hm hV W hW FW FQ,
      PartialFlag.ext (funext (Fin.lastCases ?_ fun j ↦ ?_))⟩
    · rw [CompleteFlag.forgetToPartialFlag_subspace]
      have hcond : (ι (Fin.last r)).val ≤ m := le_rfl
      change (if hi : (ι (Fin.last r)).val ≤ m then _ else _) = _
      rw [dite_eq_left hcond]
      have hlast : (⟨(ι (Fin.last r)).val, Nat.lt_succ_of_le hcond⟩ : Fin (m + 1)) =
          Fin.last m := rfl
      rw [hlast, FW.subspace_last, Submodule.map_top, Submodule.range_subtype]
    · rw [CompleteFlag.forgetToPartialFlag_subspace]
      have hcond : (ι j.castSucc).val ≤ m := hι (Fin.le_last j.castSucc)
      change (if hi : (ι j.castSucc).val ≤ m then _ else _) = _
      rw [dite_eq_left hcond]
      have hsub : FW.subspace (ιW j) = (P.subspace j.castSucc).comap W.subtype :=
        congrArg (fun E ↦ E.subspace j) hFW
      change (FW.subspace (ιW j)).map W.subtype = P.subspace j.castSucc
      rw [hsub, Submodule.map_comap_eq, Submodule.range_subtype,
        inf_eq_right.mpr (P.mono (Fin.le_last j.castSucc))]

variable {t : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

/-- When $V$ is finite-dimensional over $K$ with $\dim_K V = t$, every partial flag of profile
`oddRankProfile t` is the odd-rank subflag of some complete flag in $V$. -/
theorem oddSubflagSet_eq_univ [FiniteDimensional K V] (hV : Module.finrank K V = t) :
    oddSubflagSet K t V = Set.univ :=
  Set.eq_univ_of_forall fun Q ↦
    exists_completeFlag_forgetToPartialFlag hV (strictMono_oddRankIndex t).monotone Q

/-- When $V$ is finite-dimensional over $K$ with $\dim_K V = t$, every partial flag of profile
`evenRankProfile t` is the even-rank subflag of some complete flag in $V$. -/
theorem evenSubflagSet_eq_univ [FiniteDimensional K V] (hV : Module.finrank K V = t) :
    evenSubflagSet K t V = Set.univ :=
  Set.eq_univ_of_forall fun P ↦
    exists_completeFlag_forgetToPartialFlag hV (strictMono_evenRankIndex t).monotone P

/-- Canonical equivalence between `OddSubflag K t V` and `PartialFlag K (oddRankProfile t) V` when
$\dim_K V = t$. -/
def oddSubflagEquivPartialFlag [FiniteDimensional K V] (hV : Module.finrank K V = t) :
    OddSubflag K t V ≃ PartialFlag K (oddRankProfile t) V where
  toFun Q := Q.1
  invFun Q := ⟨Q, oddSubflagSet_eq_univ hV ▸ Set.mem_univ Q⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- Evaluation of `Module.oddSubflagEquivPartialFlag` as subtype coercion. -/
@[simp, grind =]
theorem oddSubflagEquivPartialFlag_apply [FiniteDimensional K V] (hV : Module.finrank K V = t)
    (Q : OddSubflag K t V) :
    oddSubflagEquivPartialFlag hV Q = Q.1 := rfl

/-- Underlying partial flag of `(Module.oddSubflagEquivPartialFlag hV).symm Q`. -/
@[simp, grind =]
theorem coe_oddSubflagEquivPartialFlag_symm_apply [FiniteDimensional K V]
    (hV : Module.finrank K V = t) (Q : PartialFlag K (oddRankProfile t) V) :
    ((oddSubflagEquivPartialFlag hV).symm Q : PartialFlag K (oddRankProfile t) V) = Q := rfl

/-- Canonical equivalence between `EvenSubflag K t V` and `PartialFlag K (evenRankProfile t) V`
when $\dim_K V = t$. -/
def evenSubflagEquivPartialFlag [FiniteDimensional K V] (hV : Module.finrank K V = t) :
    EvenSubflag K t V ≃ PartialFlag K (evenRankProfile t) V where
  toFun P := P.1
  invFun P := ⟨P, evenSubflagSet_eq_univ hV ▸ Set.mem_univ P⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- Evaluation of `Module.evenSubflagEquivPartialFlag` as subtype coercion. -/
@[simp, grind =]
theorem evenSubflagEquivPartialFlag_apply [FiniteDimensional K V] (hV : Module.finrank K V = t)
    (P : EvenSubflag K t V) :
    evenSubflagEquivPartialFlag hV P = P.1 := rfl

/-- Underlying partial flag of `(Module.evenSubflagEquivPartialFlag hV).symm P`. -/
@[simp, grind =]
theorem coe_evenSubflagEquivPartialFlag_symm_apply [FiniteDimensional K V]
    (hV : Module.finrank K V = t) (P : PartialFlag K (evenRankProfile t) V) :
    ((evenSubflagEquivPartialFlag hV).symm P : PartialFlag K (evenRankProfile t) V) = P := rfl

end ExtendPartialFlag

/-! ### Rank interleaving, compatibility, and functoriality on odd/even subflags -/

section Compatibility

variable {K : Type*} [DivisionRing K] {t : ℕ}
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Interleaves an odd-rank partial flag $Q$ and an even-rank partial flag $P$ by rank into a
subspace family indexed by $\mathrm{Fin}(t + 1)$, sending $0 \mapsto \bot$, $t \mapsto \top$ (for
$t > 0$), odd $1 \le i < t$ to $Q_{\lfloor i / 2 \rfloor}$, and even $1 \le i < t$ to
$P_{i / 2 - 1}$. -/
def interleaveSubflags (Q : PartialFlag K (oddRankProfile t) V)
    (P : PartialFlag K (evenRankProfile t) V) (i : Fin (t + 1)) : Submodule K V :=
  if h0 : i.val = 0 then ⊥
  else if ht : i.val < t then
    if hm : i.val % 2 = 1 then Q.subspace ⟨i.val / 2, by omega⟩
    else P.subspace ⟨i.val / 2 - 1, by omega⟩
  else ⊤

/-- Definitional unfolding of `Module.interleaveSubflags`. -/
theorem interleaveSubflags_def (Q : PartialFlag K (oddRankProfile t) V)
    (P : PartialFlag K (evenRankProfile t) V) (i : Fin (t + 1)) :
    interleaveSubflags Q P i =
      if h0 : i.val = 0 then ⊥
      else if ht : i.val < t then
        if hm : i.val % 2 = 1 then Q.subspace ⟨i.val / 2, by omega⟩
        else P.subspace ⟨i.val / 2 - 1, by omega⟩
      else ⊤ := rfl

/-- At index $0$, `Module.interleaveSubflags` evaluates to $\bot$. -/
@[simp, grind =]
theorem interleaveSubflags_zero (Q : PartialFlag K (oddRankProfile t) V)
    (P : PartialFlag K (evenRankProfile t) V) :
    interleaveSubflags Q P 0 = ⊥ := by simp [interleaveSubflags]

/-- At index `Fin.last t` for $t > 0$, `Module.interleaveSubflags` evaluates to $\top$. -/
theorem interleaveSubflags_last (ht : 0 < t) (Q : PartialFlag K (oddRankProfile t) V)
    (P : PartialFlag K (evenRankProfile t) V) :
    interleaveSubflags Q P (Fin.last t) = ⊤ := by
  rw [interleaveSubflags_def, dite_eq_right (by simp; omega), dite_eq_right (by simp)]

/-- At odd intermediate index `oddRankIndex t j`, `Module.interleaveSubflags` recovers
`Q.subspace j`. -/
@[simp, grind =]
theorem interleaveSubflags_oddRankIndex (Q : PartialFlag K (oddRankProfile t) V)
    (P : PartialFlag K (evenRankProfile t) V) (j : Fin (t / 2)) :
    interleaveSubflags Q P (oddRankIndex t j) = Q.subspace j := by
  rw [interleaveSubflags_def, dite_eq_right (by simp), dite_eq_left (by simp; omega),
    dite_eq_left (by simp)]; congr 1; ext; simp; omega

/-- At even intermediate index `evenRankIndex t j`, `Module.interleaveSubflags` recovers
`P.subspace j`. -/
@[simp, grind =]
theorem interleaveSubflags_evenRankIndex (Q : PartialFlag K (oddRankProfile t) V)
    (P : PartialFlag K (evenRankProfile t) V) (j : Fin ((t - 1) / 2)) :
    interleaveSubflags Q P (evenRankIndex t j) = P.subspace j := by
  rw [interleaveSubflags_def, dite_eq_right (by simp), dite_eq_left (by simp; omega),
    dite_eq_right (by simp)]; congr 1; ext; simp

/-- Interleaving the odd and even subflags of any complete flag $F$ recovers `F.subspace`. -/
@[simp]
theorem CompleteFlag.interleaveSubflags_oddSubflag_evenSubflag (F : CompleteFlag K t V) :
    interleaveSubflags (CompleteFlag.oddSubflag F) (CompleteFlag.evenSubflag F) = F.subspace := by
  funext i
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0; rw [hi, interleaveSubflags_zero, F.subspace_zero]
  · by_cases ht : i.val < t
    · by_cases hm : i.val % 2 = 1
      · have hi : i = oddRankIndex t ⟨i.val / 2, by omega⟩ := by ext; simp; omega
        rw [hi, interleaveSubflags_oddRankIndex, CompleteFlag.oddSubflag_subspace]
      · have hi : i = evenRankIndex t ⟨i.val / 2 - 1, by omega⟩ := by ext; simp; omega
        rw [hi, interleaveSubflags_evenRankIndex, CompleteFlag.evenSubflag_subspace]
    · have hi : i = Fin.last t := Fin.ext (by
        have h1 : i.val < t + 1 := i.isLt; have h2 := not_lt.mp ht; rw [Fin.val_last]; omega)
      rw [hi, interleaveSubflags_last (by omega), F.subspace_last]

/-- An odd-rank partial subflag $Q \in \mathcal{P}_{\mathrm{odd}}(V)$ and an even-rank partial
subflag $P \in \mathcal{P}_{\mathrm{even}}(V)$ are **compatible** if their members, interleaved by
rank, form a complete flag of length $t$ in $V$. -/
def SubflagCompatible (Q : OddSubflag K t V) (P : EvenSubflag K t V) : Prop :=
  IsCompleteFlag K t V (interleaveSubflags Q.1 P.1)

/-- Definitional unfolding of `Module.SubflagCompatible`. -/
theorem subflagCompatible_def (Q : OddSubflag K t V) (P : EvenSubflag K t V) :
    SubflagCompatible Q P = IsCompleteFlag K t V (interleaveSubflags Q.1 P.1) := rfl

/-- Characterization of `Module.SubflagCompatible` via `Module.IsCompleteFlag`. -/
@[grind =]
theorem subflagCompatible_iff {Q : OddSubflag K t V} {P : EvenSubflag K t V} :
    SubflagCompatible Q P ↔ IsCompleteFlag K t V (interleaveSubflags Q.1 P.1) := Iff.rfl

/-- For every complete flag $F \in \mathrm{Fl}_t(V)$, its odd-rank and even-rank partial subflags
form a compatible pair. -/
theorem CompleteFlag.subflagCompatible (F : CompleteFlag K t V) :
    SubflagCompatible ⟨CompleteFlag.oddSubflag F, ⟨F, rfl⟩⟩
      ⟨CompleteFlag.evenSubflag F, ⟨F, rfl⟩⟩ := by
  rw [subflagCompatible_iff, CompleteFlag.interleaveSubflags_oddSubflag_evenSubflag]
  exact F.isCompleteFlag

/-- A pair $(Q, P) \in \mathcal{P}_{\mathrm{odd}}(V) \times \mathcal{P}_{\mathrm{even}}(V)$ is
compatible if and only if there exists a complete flag $F \in \mathrm{Fl}_t(V)$ extending both $Q$
and $P$. -/
theorem subflagCompatible_iff_exists_completeFlag
    {Q : OddSubflag K t V} {P : EvenSubflag K t V} :
    SubflagCompatible Q P ↔
      ∃ F : CompleteFlag K t V,
        CompleteFlag.oddSubflag F = Q.1 ∧ CompleteFlag.evenSubflag F = P.1 := by
  constructor
  · intro h
    rw [subflagCompatible_iff, isCompleteFlag_iff] at h
    rcases h with ⟨h0, hlast, hmono, hrank⟩
    refine ⟨⟨interleaveSubflags Q.1 P.1, h0, hlast, hmono, hrank⟩, ?_, ?_⟩ <;> ext j x <;> simp
  · rintro ⟨F, hQ, hP⟩
    have hF := CompleteFlag.subflagCompatible F
    rwa [show (⟨CompleteFlag.oddSubflag F, ⟨F, rfl⟩⟩ : OddSubflag K t V) = Q from Subtype.ext hQ,
      show (⟨CompleteFlag.evenSubflag F, ⟨F, rfl⟩⟩ : EvenSubflag K t V) = P from Subtype.ext hP]
      at hF

/-- Every compatible pair $(Q, P) \in \mathcal{P}_{\mathrm{odd}}(V) \times
\mathcal{P}_{\mathrm{even}}(V)$ determines a unique complete flag $F \in \mathrm{Fl}_t(V)$ with
$F_{\mathrm{odd}} = Q$ and $F_{\mathrm{even}} = P$. -/
theorem existsUnique_completeFlag_of_subflagCompatible
    {Q : OddSubflag K t V} {P : EvenSubflag K t V} (h : SubflagCompatible Q P) :
    ∃! F : CompleteFlag K t V,
      CompleteFlag.oddSubflag F = Q.1 ∧ CompleteFlag.evenSubflag F = P.1 := by
  obtain ⟨F, hFQ, hFP⟩ := subflagCompatible_iff_exists_completeFlag.mp h
  refine ⟨F, ⟨hFQ, hFP⟩, fun F' ⟨hF'Q, hF'P⟩ ↦ CompleteFlag.ext ?_⟩
  rw [← CompleteFlag.interleaveSubflags_oddSubflag_evenSubflag F', hF'Q, hF'P, ← hFQ, ← hFP,
    CompleteFlag.interleaveSubflags_oddSubflag_evenSubflag F]

namespace OddSubflag

/-- A $K$-linear equivalence $e : V \simeq_K W$ induces a bijection
$\mathcal{P}_{\mathrm{odd}}(V) \simeq \mathcal{P}_{\mathrm{odd}}(W)$. -/
def mapEquiv (e : V ≃ₗ[K] W) : OddSubflag K t V ≃ OddSubflag K t W where
  toFun Q := ⟨PartialFlag.mapEquiv e Q.1,
    let ⟨F, hF⟩ := Q.2; ⟨CompleteFlag.mapEquiv e F, by rw [CompleteFlag.oddSubflag_mapEquiv, hF]⟩⟩
  invFun Q := ⟨PartialFlag.mapEquiv e.symm Q.1,
    let ⟨F, hF⟩ := Q.2
    ⟨CompleteFlag.mapEquiv e.symm F, by rw [CompleteFlag.oddSubflag_mapEquiv, hF]⟩⟩
  left_inv Q := Subtype.ext ((PartialFlag.mapEquiv e).left_inv Q.1)
  right_inv Q := Subtype.ext ((PartialFlag.mapEquiv e).right_inv Q.1)

/-- Underlying partial flag of `Module.OddSubflag.mapEquiv e Q`. -/
@[simp, grind =]
theorem coe_mapEquiv_apply (e : V ≃ₗ[K] W) (Q : OddSubflag K t V) :
    (mapEquiv e Q : PartialFlag K (oddRankProfile t) W) = PartialFlag.mapEquiv e Q.1 := rfl

/-- The inverse of `Module.OddSubflag.mapEquiv e` is `Module.OddSubflag.mapEquiv e.symm`. -/
@[simp]
theorem mapEquiv_symm (e : V ≃ₗ[K] W) :
    (mapEquiv e : OddSubflag K t V ≃ OddSubflag K t W).symm = mapEquiv e.symm := rfl

/-- The identity $K$-linear equivalence acts as the identity on `OddSubflag`. -/
@[simp]
theorem mapEquiv_refl : mapEquiv (LinearEquiv.refl K V) = Equiv.refl (OddSubflag K t V) := by
  ext Q j x; simp

/-- Functoriality of `Module.OddSubflag.mapEquiv` under composition of $K$-linear equivalences. -/
@[simp]
theorem mapEquiv_trans {U : Type*} [AddCommGroup U] [Module K U]
    (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] U) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁ : OddSubflag K t V ≃ _).trans (mapEquiv e₂) := by
  ext Q j x; simp

end OddSubflag

private theorem exists_linearEquiv_completeFlag_eq (F F' : CompleteFlag K t V) :
    ∃ e : V ≃ₗ[K] V, CompleteFlag.mapEquiv e F = F' := by
  obtain ⟨e₁, rfl⟩ := CompleteFlag.exists_linearEquiv_stdCompleteFlag F
  obtain ⟨e₂, rfl⟩ := CompleteFlag.exists_linearEquiv_stdCompleteFlag F'
  exact ⟨e₁.symm.trans e₂, by rw [CompleteFlag.mapEquiv_trans, Equiv.trans_apply,
    ← CompleteFlag.mapEquiv_symm, Equiv.symm_apply_apply]⟩

/-- Any two odd-rank partial subflags in $\mathcal{P}_{\mathrm{odd}}(V)$ are carried to one another
by a $K$-linear automorphism of $V$. -/
theorem OddSubflag.exists_linearEquiv_eq (Q Q' : OddSubflag K t V) :
    ∃ e : V ≃ₗ[K] V, OddSubflag.mapEquiv e Q = Q' := by
  obtain ⟨F, hF⟩ := Q.2; obtain ⟨F', hF'⟩ := Q'.2
  obtain ⟨e, he⟩ := exists_linearEquiv_completeFlag_eq F F'
  exact ⟨e, Subtype.ext (by rw [OddSubflag.coe_mapEquiv_apply, ← hF,
    ← CompleteFlag.oddSubflag_mapEquiv, he, hF'])⟩

namespace EvenSubflag

/-- A $K$-linear equivalence $e : V \simeq_K W$ induces a bijection
$\mathcal{P}_{\mathrm{even}}(V) \simeq \mathcal{P}_{\mathrm{even}}(W)$. -/
def mapEquiv (e : V ≃ₗ[K] W) : EvenSubflag K t V ≃ EvenSubflag K t W where
  toFun P := ⟨PartialFlag.mapEquiv e P.1,
    let ⟨F, hF⟩ := P.2; ⟨CompleteFlag.mapEquiv e F, by rw [CompleteFlag.evenSubflag_mapEquiv, hF]⟩⟩
  invFun P := ⟨PartialFlag.mapEquiv e.symm P.1,
    let ⟨F, hF⟩ := P.2
    ⟨CompleteFlag.mapEquiv e.symm F, by rw [CompleteFlag.evenSubflag_mapEquiv, hF]⟩⟩
  left_inv P := Subtype.ext ((PartialFlag.mapEquiv e).left_inv P.1)
  right_inv P := Subtype.ext ((PartialFlag.mapEquiv e).right_inv P.1)

/-- Underlying partial flag of `Module.EvenSubflag.mapEquiv e P`. -/
@[simp, grind =]
theorem coe_mapEquiv_apply (e : V ≃ₗ[K] W) (P : EvenSubflag K t V) :
    (mapEquiv e P : PartialFlag K (evenRankProfile t) W) = PartialFlag.mapEquiv e P.1 := rfl

/-- The inverse of `Module.EvenSubflag.mapEquiv e` is `Module.EvenSubflag.mapEquiv e.symm`. -/
@[simp]
theorem mapEquiv_symm (e : V ≃ₗ[K] W) :
    (mapEquiv e : EvenSubflag K t V ≃ EvenSubflag K t W).symm = mapEquiv e.symm := rfl

/-- The identity $K$-linear equivalence acts as the identity on `EvenSubflag`. -/
@[simp]
theorem mapEquiv_refl : mapEquiv (LinearEquiv.refl K V) = Equiv.refl (EvenSubflag K t V) := by
  ext P j x; simp

/-- Functoriality of `Module.EvenSubflag.mapEquiv` under composition of $K$-linear equivalences. -/
@[simp]
theorem mapEquiv_trans {U : Type*} [AddCommGroup U] [Module K U]
    (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] U) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁ : EvenSubflag K t V ≃ _).trans (mapEquiv e₂) := by
  ext P j x; simp

/-- Any two even-rank partial subflags in $\mathcal{P}_{\mathrm{even}}(V)$ are carried to one
another by a $K$-linear automorphism of $V$. -/
theorem exists_linearEquiv_eq (P P' : EvenSubflag K t V) :
    ∃ e : V ≃ₗ[K] V, mapEquiv e P = P' := by
  obtain ⟨F, hF⟩ := P.2; obtain ⟨F', hF'⟩ := P'.2
  obtain ⟨e, he⟩ := exists_linearEquiv_completeFlag_eq F F'
  exact ⟨e, Subtype.ext (by rw [coe_mapEquiv_apply, ← hF,
    ← CompleteFlag.evenSubflag_mapEquiv, he, hF'])⟩

end EvenSubflag

/-- $K$-linear equivalences preserve subflag compatibility. -/
@[simp]
theorem subflagCompatible_mapEquiv_iff (e : V ≃ₗ[K] W)
    {Q : OddSubflag K t V} {P : EvenSubflag K t V} :
    SubflagCompatible (OddSubflag.mapEquiv e Q) (EvenSubflag.mapEquiv e P) ↔
      SubflagCompatible Q P := by
  rw [subflagCompatible_iff_exists_completeFlag, subflagCompatible_iff_exists_completeFlag]
  constructor
  · rintro ⟨F', hQ', hP'⟩
    refine ⟨CompleteFlag.mapEquiv e.symm F', ?_, ?_⟩
    · rw [CompleteFlag.oddSubflag_mapEquiv, hQ', OddSubflag.coe_mapEquiv_apply,
        ← PartialFlag.mapEquiv_symm, Equiv.symm_apply_apply]
    · rw [CompleteFlag.evenSubflag_mapEquiv, hP', EvenSubflag.coe_mapEquiv_apply,
        ← PartialFlag.mapEquiv_symm, Equiv.symm_apply_apply]
  · rintro ⟨F, hQ, hP⟩
    exact ⟨CompleteFlag.mapEquiv e F,
      by rw [CompleteFlag.oddSubflag_mapEquiv, hQ]; rfl,
      by rw [CompleteFlag.evenSubflag_mapEquiv, hP]; rfl⟩

end Compatibility

/-! ### Common ordered basis for two complete flags -/

section CommonBasis

private theorem finrank_map_mkQ_add_finrank_inf {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (U L : Submodule K V) :
    Module.finrank K ↥(U.map L.mkQ) + Module.finrank K ↥(U ⊓ L) = Module.finrank K U := by
  let f : U →ₗ[K] V ⧸ L := L.mkQ.domRestrict U
  have hNull := LinearMap.finrank_range_add_finrank_ker f
  have hRange : LinearMap.range f = U.map L.mkQ := by ext q; simp [f]
  have hKerMap : (LinearMap.ker f).map U.subtype = U ⊓ L := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
      f, LinearMap.domRestrict_apply, ← LinearMap.mem_ker (f := L.mkQ), Submodule.ker_mkQ]
    exact ⟨fun ⟨x, hxL, hxv⟩ ↦ ⟨hxv ▸ x.2, hxv ▸ hxL⟩, fun ⟨hvU, hvL⟩ ↦ ⟨⟨v, hvU⟩, hvL, rfl⟩⟩
  have hKerDim : Module.finrank K ↥(LinearMap.ker f) = Module.finrank K ↥(U ⊓ L) := by
    have heq := ((LinearMap.ker f).equivMapOfInjective U.subtype U.injective_subtype).finrank_eq
    rw [hKerMap] at heq; exact heq
  rwa [hRange, hKerDim] at hNull

private def quotientCompleteFlagSucc {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {t : ℕ} (F : CompleteFlag K (t + 1) V) : CompleteFlag K t (V ⧸ F.subspace (Fin.succ 0)) where
  subspace m := (F.subspace m.succ).map (F.subspace (Fin.succ 0)).mkQ
  subspace_zero := by
    refine le_antisymm ?_ bot_le
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.mem_bot K).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hx)
  subspace_last := by
    have hlast : (Fin.last t).succ = Fin.last (t + 1) := rfl
    rw [hlast, F.subspace_last, Submodule.map_top,
      LinearMap.range_eq_top.mpr (F.subspace (Fin.succ 0)).mkQ_surjective]
  mono _ _ h := Submodule.map_mono (F.mono (Fin.succ_le_succ_iff.mpr h))
  finrank_subspace m := by
    have := F.finiteDimensional_ambient
    let L := F.subspace (Fin.succ 0)
    have hL_le : L ≤ F.subspace m.succ := F.mono (Fin.succ_le_succ_iff.mpr (Fin.zero_le m))
    have hsum := finrank_map_mkQ_add_finrank_inf (F.subspace m.succ) L
    have hL1 : Module.finrank K L = 1 := F.finrank_subspace (Fin.succ 0)
    have hm1 : Module.finrank K (F.subspace m.succ) = m.val + 1 := F.finrank_subspace m.succ
    rw [inf_eq_right.mpr hL_le, hL1, hm1] at hsum
    change Module.finrank K ↥((F.subspace m.succ).map L.mkQ) = m.val; omega

private def quotientCompleteFlagPivot {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {t : ℕ} (F' : CompleteFlag K (t + 1) V) (L : Submodule K V) (hL : Module.finrank K L = 1)
    (r : Fin (t + 1)) (hr_le : L ≤ F'.subspace r.succ)
    (hinf_bot : F'.subspace r.castSucc ⊓ L = ⊥) : CompleteFlag K t (V ⧸ L) :=
  have := F'.finiteDimensional_ambient
  have hVQ : Module.finrank K (V ⧸ L) = t := by
    have hsum := L.finrank_quotient_add_finrank; rw [hL, F'.finrank_ambient] at hsum; omega
  have hdim : ∀ m : Fin (t + 1),
      Module.finrank K ↥((F'.subspace (r.succ.succAbove m)).map L.mkQ) = m.val := fun m ↦ by
    have hsum := finrank_map_mkQ_add_finrank_inf (F'.subspace (r.succ.succAbove m)) L
    by_cases hm : m.castSucc < r.succ
    · rw [Fin.succAbove_of_castSucc_lt _ _ hm] at hsum ⊢
      have hmle : m.castSucc ≤ r.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_castSucc]
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hm; omega
      have hinf : F'.subspace m.castSucc ⊓ L = ⊥ :=
        eq_bot_iff.mpr ((inf_le_inf_right L (F'.mono hmle)).trans hinf_bot.le)
      rw [hinf, finrank_bot, add_zero, F'.finrank_subspace, Fin.val_castSucc] at hsum; exact hsum
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hm)] at hsum ⊢
      have hrle : r.succ ≤ m.succ := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_succ]
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hm; omega
      rw [inf_eq_right.mpr (hr_le.trans (F'.mono hrle)), hL, F'.finrank_subspace,
        Fin.val_succ] at hsum
      omega
  { subspace := fun m ↦ (F'.subspace (r.succ.succAbove m)).map L.mkQ
    subspace_zero := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos r), Fin.castSucc_zero,
        F'.subspace_zero, Submodule.map_bot]
    subspace_last := Submodule.eq_top_of_finrank_eq ((hdim (Fin.last t)).trans hVQ.symm)
    mono := fun _ _ h ↦ Submodule.map_mono (F'.mono ((Fin.strictMono_succAbove r.succ).monotone h))
    finrank_subspace := hdim }

private noncomputable def optionSuccAboveEquiv {t : ℕ} (r : Fin (t + 1)) :
    Option (Fin t) ≃ Fin (t + 1) :=
  Equiv.ofBijective (fun o ↦ Option.casesOn o r r.succAbove)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact (r.succAbove_ne b h.symm).elim
      · exact (r.succAbove_ne a h).elim
      · exact congrArg some (Fin.succAbove_right_injective h), by simp⟩)

/-- Any two complete flags $F, F' \in \mathrm{Fl}_t(V)$ over a division ring $K$ are induced by two
orderings of a common basis $b : \mathrm{Basis}\,(\mathrm{Fin}\,t)\,K\,V$, so that
$F = \mathrm{ofBasis}(b)$ and $F' = \mathrm{ofBasis}(b.\mathrm{reindex}\,\pi^{-1})$ for some
permutation $\pi \in S_t$. -/
theorem CompleteFlag.exists_common_basis {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {t : ℕ} (F F' : CompleteFlag K t V) :
    ∃ (b : Module.Basis (Fin t) K V) (π : Equiv.Perm (Fin t)),
      CompleteFlag.ofBasis b = F ∧ CompleteFlag.ofBasis (b.reindex π.symm) = F' := by
  induction t generalizing V with
  | zero =>
    have hbot : (⊥ : Submodule K V) = ⊤ := F.subspace_zero.symm.trans F.subspace_last
    have : Subsingleton V := (Submodule.subsingleton_iff K).mp (subsingleton_of_bot_eq_top hbot)
    let b : Module.Basis (Fin 0) K V :=
      Module.Basis.mk (v := Fin.elim0) linearIndependent_empty_type fun x _ ↦ by
        rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    refine ⟨b, Equiv.refl (Fin 0), ?_, ?_⟩ <;> · ext i x; fin_cases i; simp
  | succ t ih =>
    classical
    have := F.finiteDimensional_ambient
    let L : Submodule K V := F.subspace (Fin.succ 0)
    have hL_dim : Module.finrank K L = 1 := F.finrank_subspace (Fin.succ 0)
    obtain ⟨v₀, hv₀L, hv₀_bot⟩ :=
      IsConcreteLE.exists_of_lt (F.subspace_zero ▸ F.strictMono_subspace (Fin.succ_pos 0))
    have hv₀_ne : v₀ ≠ 0 := by simpa using hv₀_bot
    have hspan_v₀ : (K ∙ v₀) = L :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v₀ L).mpr hv₀L)
        ((finrank_span_singleton hv₀_ne).trans hL_dim.symm)
    have hex_pivot : ∃ k : ℕ, ∃ hk : k < t + 1, L ≤ F'.subspace (⟨k, hk⟩ : Fin (t + 1)).succ :=
      ⟨t, Nat.lt_succ_self t, by
        change L ≤ F'.subspace (Fin.last (t + 1)); rw [F'.subspace_last]; exact le_top⟩
    let rNat : ℕ := Nat.find hex_pivot
    have hr_lt : rNat < t + 1 := (Nat.find_spec hex_pivot).1
    let r : Fin (t + 1) := ⟨rNat, hr_lt⟩
    have hr_le : L ≤ F'.subspace r.succ := (Nat.find_spec hex_pivot).2
    have hr_not_le : ¬ L ≤ F'.subspace r.castSucc := by
      rcases Nat.eq_zero_or_pos rNat with hr0 | hrpos
      · rw [show r.castSucc = 0 from Fin.ext hr0, F'.subspace_zero]
        exact fun hle ↦ hv₀_ne (by simpa using hle hv₀L)
      · intro hle
        refine Nat.find_min hex_pivot (Nat.sub_lt hrpos Nat.one_pos) ⟨by omega, ?_⟩
        have heq : (⟨rNat - 1, by omega⟩ : Fin (t + 1)).succ = r.castSucc := by
          ext; simp [r]; omega
        rwa [heq]
    have hv₀_not_mem : v₀ ∉ F'.subspace r.castSucc := fun hm ↦
      hr_not_le (hspan_v₀ ▸ (Submodule.span_singleton_le_iff_mem v₀ _).mpr hm)
    have hinf_bot : F'.subspace r.castSucc ⊓ L = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hxF', hxL⟩
      have hxL' : x ∈ (K ∙ v₀) := hspan_v₀.symm ▸ hxL
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxL'
      by_cases hc : c = 0
      · simp [hc]
      · exact (hv₀_not_mem ((Submodule.smul_mem_iff _ hc).mp hxF')).elim
    obtain ⟨bBar, σ, hbBar, hbBar'⟩ :=
      ih (quotientCompleteFlagSucc F) (quotientCompleteFlagPivot F' L hL_dim r hr_le hinf_bot)
    have hb_mem_F' : ∀ p : Fin t,
        bBar p ∈ (F'.subspace (r.succ.succAbove (σ.symm p).succ)).map L.mkQ := fun p ↦ by
      have hself := (bBar.reindex σ.symm).self_mem_flag (i := σ.symm p) Fin.castSucc_lt_succ
      have hflag : (bBar.reindex σ.symm).flag (σ.symm p).succ =
          (F'.subspace (r.succ.succAbove (σ.symm p).succ)).map L.mkQ :=
        congrArg (fun G ↦ G.subspace (σ.symm p).succ) hbBar'
      rw [hflag, Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hself
      exact hself
    let u : Fin t → V := fun p ↦ (Submodule.mem_map.mp (hb_mem_F' p)).choose
    have hu_F' : ∀ p : Fin t, u p ∈ F'.subspace (r.succ.succAbove (σ.symm p).succ) :=
      fun p ↦ (Submodule.mem_map.mp (hb_mem_F' p)).choose_spec.1
    have hu_mkQ : ∀ p : Fin t, L.mkQ (u p) = bBar p :=
      fun p ↦ (Submodule.mem_map.mp (hb_mem_F' p)).choose_spec.2
    have hu_F : ∀ p : Fin t, u p ∈ F.subspace p.succ.succ := fun p ↦ by
      have hself : bBar p ∈ bBar.flag p.succ := bBar.self_mem_flag Fin.castSucc_lt_succ
      have hflag : bBar.flag p.succ = (F.subspace p.succ.succ).map L.mkQ :=
        congrArg (fun G ↦ G.subspace p.succ) hbBar
      rw [hflag, Submodule.mem_map] at hself
      obtain ⟨w, hw, hwq⟩ := hself
      have hdiff : u p - w ∈ L := by
        rw [← Submodule.ker_mkQ L, LinearMap.mem_ker, map_sub, hu_mkQ, hwq, sub_self]
      have hL_le : L ≤ F.subspace p.succ.succ :=
        F.mono (Fin.succ_le_succ_iff.mpr (Fin.zero_le p.succ))
      simpa using (F.subspace p.succ.succ).add_mem (hL_le hdiff) hw
    let v : Fin (t + 1) → V := Fin.cons v₀ u
    have hv_li : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_succ] at hc
      have hmap := congrArg L.mkQ hc
      have hv₀q : L.mkQ v₀ = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
      rw [map_add, map_smul, show v 0 = v₀ from rfl, hv₀q, smul_zero, zero_add, map_sum] at hmap
      have hq : ∑ p : Fin t, c p.succ • bBar p = 0 := by
        have hzero : L.mkQ 0 = 0 := map_zero L.mkQ; rw [hzero] at hmap
        simpa only [v, Fin.cons_succ, map_smul, hu_mkQ] using hmap
      have hc_succ : ∀ p : Fin t, c p.succ = 0 :=
        Fintype.linearIndependent_iff.mp bBar.linearIndependent (fun p ↦ c p.succ) hq
      have hsum0 : ∑ p : Fin t, c p.succ • v p.succ = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [hc_succ p]
      rw [hsum0, add_zero] at hc
      exact Fin.cases ((smul_eq_zero.mp hc).resolve_right hv₀_ne) hc_succ
    let b : Module.Basis (Fin (t + 1)) K V :=
      basisOfLinearIndependentOfCardEqFinrank hv_li
        ((Fintype.card_fin (t + 1)).trans F.finrank_ambient.symm)
    have hb_apply : (b : Fin (t + 1) → V) = Fin.cons v₀ u :=
      coe_basisOfLinearIndependentOfCardEqFinrank _ _
    let π : Equiv.Perm (Fin (t + 1)) :=
      (optionSuccAboveEquiv r).symm.trans ((Equiv.optionCongr σ).trans (optionSuccAboveEquiv 0))
    have hπ_r : π r = 0 := by
      have hr_eq : (optionSuccAboveEquiv r).symm r = none :=
        (optionSuccAboveEquiv r).symm_apply_eq.mpr rfl
      change optionSuccAboveEquiv 0 (Equiv.optionCongr σ ((optionSuccAboveEquiv r).symm r)) = 0
      rw [hr_eq]; rfl
    have hπ_succAbove : ∀ q : Fin t, π (r.succAbove q) = (σ q).succ := fun q ↦ by
      have hq_eq : (optionSuccAboveEquiv r).symm (r.succAbove q) = some q :=
        (optionSuccAboveEquiv r).symm_apply_eq.mpr rfl
      change optionSuccAboveEquiv 0
        (Equiv.optionCongr σ ((optionSuccAboveEquiv r).symm (r.succAbove q))) = (σ q).succ
      rw [hq_eq]; exact congr_fun Fin.succAbove_zero (σ q)
    refine ⟨b, π, CompleteFlag.ext (funext fun i ↦ ?_), CompleteFlag.ext (funext fun j ↦ ?_)⟩
    · rw [CompleteFlag.ofBasis_subspace]
      refine Submodule.eq_of_le_of_finrank_eq (b.flag_le_iff.mpr ?_)
        (((CompleteFlag.ofBasis b).finrank_subspace i).trans (F.finrank_subspace i).symm)
      refine Fin.cases ?_ ?_
      · intro h0i
        rw [congr_fun hb_apply 0, Fin.cons_zero]
        exact F.mono (Fin.castSucc_lt_iff_succ_le.mp h0i) hv₀L
      · intro p hpi
        rw [congr_fun hb_apply p.succ, Fin.cons_succ]
        exact F.mono (Fin.castSucc_lt_iff_succ_le.mp hpi) (hu_F p)
    · rw [CompleteFlag.ofBasis_subspace]
      refine Submodule.eq_of_le_of_finrank_eq ((b.reindex π.symm).flag_le_iff.mpr ?_)
        (((CompleteFlag.ofBasis (b.reindex π.symm)).finrank_subspace j).trans
          (F'.finrank_subspace j).symm)
      intro k hkj
      obtain ⟨(_ | q), rfl⟩ := (optionSuccAboveEquiv r).surjective k
      · rw [Module.Basis.reindex_apply, Equiv.symm_symm]
        change b (π (optionSuccAboveEquiv r none)) ∈ F'.subspace j
        have hnone : optionSuccAboveEquiv r none = r := rfl
        rw [hnone, hπ_r, congr_fun hb_apply 0, Fin.cons_zero]
        exact F'.mono (Fin.castSucc_lt_iff_succ_le.mp hkj) (hr_le hv₀L)
      · rw [Module.Basis.reindex_apply, Equiv.symm_symm]
        change b (π (optionSuccAboveEquiv r (some q))) ∈ F'.subspace j
        have hsome : optionSuccAboveEquiv r (some q) = r.succAbove q := rfl
        rw [hsome, hπ_succAbove q, congr_fun hb_apply (σ q).succ, Fin.cons_succ]
        have hidx : r.succ.succAbove (σ.symm (σ q)).succ = (r.succAbove q).succ := by
          rw [Equiv.symm_apply_apply]
          by_cases hqr : q.castSucc < r
          · rw [Fin.succAbove_of_castSucc_lt r q hqr, Fin.succAbove_of_castSucc_lt r.succ q.succ
              (Fin.succ_lt_succ_iff.mpr hqr), Fin.castSucc_succ]
          · rw [Fin.succAbove_of_le_castSucc r q (not_lt.mp hqr),
              Fin.succAbove_of_le_castSucc r.succ q.succ
                (Fin.succ_le_succ_iff.mpr (not_lt.mp hqr))]
        have hmem : u (σ q) ∈ F'.subspace ((r.succAbove q).succ) := hidx ▸ hu_F' (σ q)
        exact F'.mono (Fin.castSucc_lt_iff_succ_le.mp hkj) hmem

end CommonBasis

/-! ### Odd-even transposition sort and alternating flag routing -/

section OddEvenRouting

/-- One round of odd-even transposition sorting at parity phase $p$ on a tuple
$u : \mathrm{Fin}\,t \to \alpha$, comparing and sorting every disjoint adjacent pair $(k, k + 1)$
with $k \equiv p \pmod 2$. -/
def oddEvenStep {t : ℕ} {α : Type*} [LinearOrder α] (p : ℕ) (u : Fin t → α) (i : Fin t) : α :=
  if h1 : i.val + 1 < t ∧ i.val % 2 = p % 2 then min (u i) (u ⟨i.val + 1, h1.1⟩)
  else if h0 : 0 < i.val ∧ (i.val - 1) % 2 = p % 2 then max (u ⟨i.val - 1, by omega⟩) (u i)
  else u i

/-- Definitional unfolding of `Module.oddEvenStep`. -/
theorem oddEvenStep_def {t : ℕ} {α : Type*} [LinearOrder α] (p : ℕ) (u : Fin t → α) (i : Fin t) :
    oddEvenStep p u i =
      if h1 : i.val + 1 < t ∧ i.val % 2 = p % 2 then min (u i) (u ⟨i.val + 1, h1.1⟩)
      else if h0 : 0 < i.val ∧ (i.val - 1) % 2 = p % 2 then max (u ⟨i.val - 1, by omega⟩) (u i)
      else u i := rfl

/-- Iterates $n$ alternating rounds of `Module.oddEvenStep` starting at parity phase $p$. -/
def oddEvenRun {t : ℕ} {α : Type*} [LinearOrder α] :
    ℕ → ℕ → (Fin t → α) → (Fin t → α)
  | _, 0, u => u
  | p, n + 1, u => oddEvenRun (p + 1) n (oddEvenStep p u)

/-- Zero rounds of `Module.oddEvenRun` act as the identity. -/
@[simp, grind =]
theorem oddEvenRun_zero {t : ℕ} {α : Type*} [LinearOrder α] (p : ℕ) (u : Fin t → α) :
    oddEvenRun p 0 u = u := rfl

/-- Unrolling the first round of `Module.oddEvenRun`. -/
@[simp, grind =]
theorem oddEvenRun_succ {t : ℕ} {α : Type*} [LinearOrder α] (p n : ℕ) (u : Fin t → α) :
    oddEvenRun p (n + 1) u = oddEvenRun (p + 1) n (oddEvenStep p u) := rfl

/-- Odd-even transposition sort on $u : \mathrm{Fin}\,t \to \alpha$, applying $t$ alternating
compare-and-swap rounds starting with even-indexed adjacent pairs $(0, 1), (2, 3), \dots$ (the odd
positions $1, 3, \dots$ in $1$-based indexing). -/
def oddEvenSort {t : ℕ} {α : Type*} [LinearOrder α] (u : Fin t → α) : Fin t → α :=
  oddEvenRun 0 t u

/-- Definitional unfolding of `Module.oddEvenSort` as `Module.oddEvenRun 0 t`. -/
theorem oddEvenSort_def {t : ℕ} {α : Type*} [LinearOrder α] (u : Fin t → α) :
    oddEvenSort u = oddEvenRun 0 t u := rfl

private theorem oddEvenRun_succ_right {t : ℕ} {α : Type*} [LinearOrder α]
    (p n : ℕ) (u : Fin t → α) :
    oddEvenRun p (n + 1) u = oddEvenStep (p + n) (oddEvenRun p n u) := by
  induction n generalizing p u with
  | zero => rfl
  | succ n ih =>
    rw [oddEvenRun_succ, ih (p + 1) (oddEvenStep p u), ← oddEvenRun_succ,
      show p + 1 + n = p + (n + 1) by omega]

private def swapPermFun {t : ℕ} {α : Type*} [LinearOrder α] (p : ℕ) (u : Fin t → α) (i : Fin t) :
    Fin t :=
  if h1 : i.val + 1 < t ∧ i.val % 2 = p % 2 then
    if u ⟨i.val + 1, h1.1⟩ < u i then ⟨i.val + 1, h1.1⟩ else i
  else if h0 : 0 < i.val ∧ (i.val - 1) % 2 = p % 2 then
    if u i < u ⟨i.val - 1, by omega⟩ then ⟨i.val - 1, by omega⟩ else i
  else i

private theorem swapPermFun_involutive {t : ℕ} {α : Type*} [LinearOrder α]
    (p : ℕ) (u : Fin t → α) : Function.Involutive (swapPermFun p u) := fun i ↦ by
  by_cases h1 : i.val + 1 < t ∧ i.val % 2 = p % 2
  · by_cases hlt1 : u ⟨i.val + 1, h1.1⟩ < u i
    · have hi1 : swapPermFun p u i = ⟨i.val + 1, h1.1⟩ := by simp [swapPermFun, h1, hlt1]
      have hn1 : ¬ ((i.val + 1) + 1 < t ∧ (i.val + 1) % 2 = p % 2) := by omega
      have hp0 : 0 < i.val + 1 ∧ ((i.val + 1) - 1) % 2 = p % 2 := ⟨by omega, h1.2⟩
      have heq : (⟨(i.val + 1) - 1, by omega⟩ : Fin t) = i := by ext; simp
      rw [hi1, swapPermFun, dite_eq_right hn1, dite_eq_left hp0, heq, ite_eq_left hlt1]
    · rw [show swapPermFun p u i = i by simp [swapPermFun, h1, hlt1],
        swapPermFun, dite_eq_left h1, ite_eq_right hlt1]
  · by_cases h0 : 0 < i.val ∧ (i.val - 1) % 2 = p % 2
    · by_cases hlt0 : u i < u ⟨i.val - 1, by omega⟩
      · have hi0 : swapPermFun p u i = ⟨i.val - 1, by omega⟩ := by
          simp [swapPermFun, h1, h0, hlt0]
        have hp1 : (i.val - 1) + 1 < t ∧ (i.val - 1) % 2 = p % 2 := ⟨by omega, h0.2⟩
        have heq : (⟨(i.val - 1) + 1, hp1.1⟩ : Fin t) = i := by ext; simp; omega
        rw [hi0, swapPermFun, dite_eq_left hp1, heq, ite_eq_left hlt0]
      · rw [show swapPermFun p u i = i by simp [swapPermFun, h1, h0, hlt0],
          swapPermFun, dite_eq_right h1, dite_eq_left h0, ite_eq_right hlt0]
    · rw [show swapPermFun p u i = i by simp [swapPermFun, h1, h0],
        swapPermFun, dite_eq_right h1, dite_eq_right h0]

private def swapPerm {t : ℕ} {α : Type*} [LinearOrder α] (p : ℕ) (u : Fin t → α) :
    Equiv.Perm (Fin t) where
  toFun := swapPermFun p u
  invFun := swapPermFun p u
  left_inv := swapPermFun_involutive p u
  right_inv := swapPermFun_involutive p u

private theorem comp_swapPerm {t : ℕ} {α : Type*} [LinearOrder α] (p : ℕ) (u : Fin t → α) :
    u ∘ swapPerm p u = oddEvenStep p u := by
  funext i
  change u (swapPermFun p u i) = oddEvenStep p u i
  simp only [swapPermFun, oddEvenStep]
  split_ifs with h1 hlt1 h0 hlt0
  · exact (min_eq_right hlt1.le).symm
  · exact (min_eq_left (not_lt.mp hlt1)).symm
  · exact (max_eq_left hlt0.le).symm
  · exact (max_eq_right (not_lt.mp hlt0)).symm
  · rfl

private theorem card_false_oddEvenRun {t : ℕ} (p n : ℕ) (u : Fin t → Bool) :
    (Finset.univ.filter fun i ↦ oddEvenRun p n u i = false).card =
      (Finset.univ.filter fun i ↦ u i = false).card := by
  induction n generalizing p u with
  | zero => rfl
  | succ n ih =>
    rw [oddEvenRun_succ, ih, ← comp_swapPerm]
    simp only [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv (swapPerm p u) fun _ ↦ Iff.rfl)

private theorem comp_oddEvenRun_of_monotone {t : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) (p n : ℕ) (u : Fin t → α) :
    f ∘ oddEvenRun p n u = oddEvenRun p n (f ∘ u) := by
  have hstep : ∀ (q : ℕ) (v : Fin t → α),
      f ∘ oddEvenStep q v = oddEvenStep q (f ∘ v) := fun q v ↦ by
    funext i; simp only [Function.comp_apply, oddEvenStep]
    split_ifs <;> first | exact hf.map_min | exact hf.map_max | rfl
  induction n generalizing p u with
  | zero => rfl
  | succ n ih => rw [oddEvenRun_succ, ih, hstep, ← oddEvenRun_succ]

private theorem oddEvenRun_mono {t : ℕ} {α : Type*} [LinearOrder α] (p n : ℕ)
    {u v : Fin t → α} (h : u ≤ v) :
    oddEvenRun p n u ≤ oddEvenRun p n v := by
  induction n generalizing p u v with
  | zero => exact h
  | succ n ih =>
    refine ih (p + 1) fun i ↦ ?_; simp only [oddEvenStep]
    split_ifs <;> first | exact min_le_min (h _) (h _) | exact max_le_max (h _) (h _) | exact h i

private theorem oddEvenStep_of_monotone {t : ℕ} {α : Type*} [LinearOrder α] (p : ℕ)
    {u : Fin t → α} (hu : Monotone u) :
    oddEvenStep p u = u := by
  funext i; simp only [oddEvenStep]; split_ifs with h1 h0
  · exact min_eq_left (hu (show i ≤ ⟨i.val + 1, h1.1⟩ by simp [Fin.le_iff_val_le_val]))
  · exact max_eq_right (hu (show ⟨i.val - 1, by omega⟩ ≤ i by simp [Fin.le_iff_val_le_val]))
  · rfl

private theorem oddEvenStep_zero_eq_false {t : ℕ} (p : ℕ) {u : Fin (t + 1) → Bool}
    (hu : u 0 = false) :
    oddEvenStep p u 0 = false ∧ Fin.tail (oddEvenStep p u) = oddEvenStep (p + 1) (Fin.tail u) := by
  refine ⟨by simp only [oddEvenStep, Fin.val_zero]; split_ifs <;> simp [hu], funext fun j ↦ ?_⟩
  simp only [Fin.tail, oddEvenStep, Fin.val_succ]
  split_ifs with h1L h1R h0R h0L _ _ _ _ <;> try omega
  · rfl
  · rw [show (⟨(j.val + 1) - 1, by omega⟩ : Fin (t + 1)) = (⟨j.val - 1, by omega⟩ : Fin t).succ
      by ext; simp; omega]
  · have hj0 : j.val = 0 := by omega
    rw [show (⟨(j.val + 1) - 1, by omega⟩ : Fin (t + 1)) = 0 by ext; simp [hj0], hu]; simp
  · rfl

private theorem oddEvenRun_zero_eq_false {t : ℕ} (p n : ℕ) {u : Fin (t + 1) → Bool}
    (hu : u 0 = false) :
    oddEvenRun p n u 0 = false ∧
      Fin.tail (oddEvenRun p n u) = oddEvenRun (p + 1) n (Fin.tail u) := by
  induction n generalizing p u with
  | zero => exact ⟨hu, rfl⟩
  | succ n ih =>
    obtain ⟨h0, htail⟩ := oddEvenStep_zero_eq_false p hu
    obtain ⟨h0', htail'⟩ := ih (p + 1) h0
    rw [oddEvenRun_succ, htail', htail, ← oddEvenRun_succ]; exact ⟨h0', rfl⟩

private theorem oddEvenStep_last_eq_true {t : ℕ} (p : ℕ) {u : Fin (t + 1) → Bool}
    (hu : u (Fin.last t) = true) :
    oddEvenStep p u (Fin.last t) = true ∧
      Fin.init (oddEvenStep p u) = oddEvenStep p (Fin.init u) := by
  refine ⟨by simp only [oddEvenStep, Fin.val_last]; split_ifs <;> first | omega | simp [hu],
    funext fun j ↦ ?_⟩
  simp only [Fin.init, oddEvenStep, Fin.val_castSucc]
  by_cases h1 : j.val + 1 < t ∧ j.val % 2 = p % 2
  · rw [dite_eq_left ⟨by omega, h1.2⟩, dite_eq_left h1]; rfl
  · by_cases hlast : j.val + 1 = t ∧ j.val % 2 = p % 2
    · have h1L : j.val + 1 < t + 1 ∧ j.val % 2 = p % 2 := ⟨by omega, hlast.2⟩
      have h0R : ¬ (0 < j.val ∧ (j.val - 1) % 2 = p % 2) := by omega
      rw [dite_eq_left h1L, dite_eq_right h1, dite_eq_right h0R,
        show (⟨j.val + 1, h1L.1⟩ : Fin (t + 1)) = Fin.last t from Fin.ext hlast.1, hu]; simp
    · have h1L : ¬ (j.val + 1 < t + 1 ∧ j.val % 2 = p % 2) := by omega
      rw [dite_eq_right h1L, dite_eq_right h1]
      by_cases h0 : 0 < j.val ∧ (j.val - 1) % 2 = p % 2
      · rw [dite_eq_left h0, dite_eq_left h0]; rfl
      · rw [dite_eq_right h0, dite_eq_right h0]

private theorem oddEvenRun_last_eq_true {t : ℕ} (p n : ℕ) {u : Fin (t + 1) → Bool}
    (hu : u (Fin.last t) = true) :
    oddEvenRun p n u (Fin.last t) = true ∧
      Fin.init (oddEvenRun p n u) = oddEvenRun p n (Fin.init u) := by
  induction n generalizing p u with
  | zero => exact ⟨hu, rfl⟩
  | succ n ih =>
    obtain ⟨hl, hinit⟩ := oddEvenStep_last_eq_true p hu
    obtain ⟨hl', hinit'⟩ := ih (p + 1) hl
    rw [oddEvenRun_succ, hinit', hinit, ← oddEvenRun_succ]; exact ⟨hl', rfl⟩

private theorem monotone_of_zero_false_tail {t : ℕ} {u : Fin (t + 1) → Bool}
    (h0 : u 0 = false) (ht : Monotone (Fin.tail u)) : Monotone u := by
  refine Fin.cases (fun _ ↦ by simp [h0]) (fun i ↦ Fin.cases ?_ fun _ hij ↦ ?_)
  · intro hij; exact absurd hij (Fin.not_le.mpr (Fin.succ_pos i))
  · exact ht (Fin.succ_le_succ_iff.mp hij)

private theorem monotone_of_last_true_init {t : ℕ} {u : Fin (t + 1) → Bool}
    (hl : u (Fin.last t) = true) (hi : Monotone (Fin.init u)) : Monotone u := by
  refine Fin.lastCases ?_ (fun _ ↦ Fin.lastCases (fun _ ↦ by simp [hl]) fun _ hij ↦ ?_)
  · refine Fin.lastCases (fun _ ↦ le_rfl) fun j hij ↦ ?_
    exact absurd hij (Fin.not_le.mpr (Fin.castSucc_lt_last j))
  · exact hi (Fin.castSucc_le_castSucc_iff.mp hij)

private theorem bool_eq_true_of_monotone_card_false {n : ℕ} {g : Fin n → Bool}
    (hg : Monotone g) {j : Fin n}
    (hj : (Finset.univ.filter fun i ↦ g i = false).card ≤ j.val) : g j = true := by
  cases hgj : g j
  · exfalso
    have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i ↦ g i = false := fun i hi ↦ by
      have hle : g i ≤ false := hgj ▸ hg (Finset.mem_Iic.mp hi)
      have hgi : g i = false := by cases h : g i <;> [rfl; exact absurd (h ▸ hle) (by decide)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iic] at hcard; omega
  · rfl

private theorem bool_eq_false_of_monotone_card_false {n : ℕ} {g : Fin n → Bool}
    (hg : Monotone g) {j : Fin n}
    (hj : j.val < (Finset.univ.filter fun i ↦ g i = false).card) : g j = false := by
  cases hgj : g j
  · rfl
  · exfalso
    have hsub : (Finset.univ.filter fun i ↦ g i = false) ⊆ Finset.Iio j := fun i hi ↦ by
      rw [Finset.mem_Iio]; by_contra hge
      have hle : true ≤ g i := hgj ▸ hg (not_lt.mp hge)
      rw [(Finset.mem_filter.mp hi).2] at hle; exact absurd hle (by decide)
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iio] at hcard; omega

private theorem oddEvenStep_of_sandwich {t m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ t)
    (q : ℕ) {w : Fin (t + 1) → Bool}
    (hw_false : ∀ i : Fin (t + 1), i.val < m - 1 → w i = false)
    (hw_true : ∀ i : Fin (t + 1), m + 1 ≤ i.val → w i = true)
    (hwa_t : w ⟨m - 1, by omega⟩ = true) (hwa'_f : w ⟨m, by omega⟩ = false)
    (hpar : (m - 1) % 2 = q % 2) :
    ∀ i : Fin (t + 1), oddEvenStep q w i = decide (m ≤ i.val) := fun i ↦ by
  have hm1_lt : m - 1 < t + 1 := by omega
  have hm_lt : m < t + 1 := by omega
  by_cases hi_lt : i.val < m - 1
  · by_cases h1 : i.val + 1 < t + 1 ∧ i.val % 2 = q % 2
    · have hi1_lt : i.val + 1 < m - 1 := by
        by_contra hge
        have hi_eq : i.val = m - 2 := by omega
        have hpar_i : (m - 2) % 2 = q % 2 := hi_eq ▸ h1.2
        omega
      rw [oddEvenStep_def, dite_eq_left h1, hw_false i hi_lt, hw_false ⟨i.val + 1, h1.1⟩ hi1_lt]
      simp; omega
    · by_cases h0 : 0 < i.val ∧ (i.val - 1) % 2 = q % 2
      · rw [oddEvenStep_def, dite_eq_right h1, dite_eq_left h0,
          hw_false ⟨i.val - 1, by omega⟩ (by simp; omega), hw_false i hi_lt]; simp; omega
      · rw [oddEvenStep_def, dite_eq_right h1, dite_eq_right h0, hw_false i hi_lt]; simp; omega
  · by_cases hi_ge : m + 1 ≤ i.val
    · by_cases h1 : i.val + 1 < t + 1 ∧ i.val % 2 = q % 2
      · rw [oddEvenStep_def, dite_eq_left h1, hw_true i hi_ge,
          hw_true ⟨i.val + 1, h1.1⟩ (by simp; omega)]; simp; omega
      · by_cases h0 : 0 < i.val ∧ (i.val - 1) % 2 = q % 2
        · have hi0_ge : m + 1 ≤ i.val - 1 := by
            by_contra hlt
            have hi_eq : i.val = m + 1 := by omega
            have hpar_i : m % 2 = q % 2 := by simpa [hi_eq] using h0.2
            omega
          rw [oddEvenStep_def, dite_eq_right h1, dite_eq_left h0,
            hw_true ⟨i.val - 1, by omega⟩ hi0_ge, hw_true i hi_ge]; simp; omega
        · rw [oddEvenStep_def, dite_eq_right h1, dite_eq_right h0, hw_true i hi_ge]; simp; omega
    · by_cases hi_a : i.val = m - 1
      · have h1 : i.val + 1 < t + 1 ∧ i.val % 2 = q % 2 := ⟨by omega, hi_a ▸ hpar⟩
        have hwi : w i = true := (show i = ⟨m - 1, hm1_lt⟩ from Fin.ext hi_a) ▸ hwa_t
        have hw1 : w ⟨i.val + 1, h1.1⟩ = false :=
          (show (⟨i.val + 1, h1.1⟩ : Fin (t + 1)) = ⟨m, hm_lt⟩ from
            Fin.ext (by simp [hi_a]; omega)) ▸ hwa'_f
        rw [oddEvenStep_def, dite_eq_left h1, hwi, hw1]; simp [hi_a]; omega
      · have hi_m : i.val = m := by omega
        have hn1 : ¬ (i.val + 1 < t + 1 ∧ i.val % 2 = q % 2) := by omega
        have h0 : 0 < i.val ∧ (i.val - 1) % 2 = q % 2 := ⟨by omega, by rw [hi_m]; exact hpar⟩
        have hw0 : w ⟨i.val - 1, by omega⟩ = true :=
          (show (⟨i.val - 1, by omega⟩ : Fin (t + 1)) = ⟨m - 1, hm1_lt⟩ from
            Fin.ext (by simp [hi_m])) ▸ hwa_t
        have hwi : w i = false := (show i = ⟨m, hm_lt⟩ from Fin.ext hi_m) ▸ hwa'_f
        rw [oddEvenStep_def, dite_eq_right hn1, dite_eq_left h0, hw0, hwi]; simp [hi_m]

private theorem monotone_oddEvenStep_of_sandwich {t m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ t)
    (q : ℕ) {w : Fin (t + 1) → Bool}
    (hw_false : ∀ i : Fin (t + 1), i.val < m - 1 → w i = false)
    (hw_true : ∀ i : Fin (t + 1), m + 1 ≤ i.val → w i = true)
    (hprev : ¬ (m - 1) % 2 = q % 2 → w ⟨m - 1, by omega⟩ ≤ w ⟨m, by omega⟩) :
    Monotone (oddEvenStep q w) := by
  let a : Fin (t + 1) := ⟨m - 1, by omega⟩
  let a' : Fin (t + 1) := ⟨m, by omega⟩
  by_cases hwa : w a ≤ w a'
  · have hw_mono : Monotone w := fun i j hij ↦ by
      have hij' : i.val ≤ j.val := hij
      by_cases hi_lt : i.val < m - 1
      · simp [hw_false i hi_lt]
      · by_cases hj_ge : m + 1 ≤ j.val
        · simp [hw_true j hj_ge]
        · by_cases hi_eq : i.val = m - 1
          · by_cases hj_eq : j.val = m - 1
            · rw [show i = a from Fin.ext hi_eq, show j = a from Fin.ext hj_eq]
            · have hj_m : j.val = m := by omega
              rw [show i = a from Fin.ext hi_eq, show j = a' from Fin.ext hj_m]; exact hwa
          · have hi_m : i.val = m := by omega
            have hj_m : j.val = m := by omega
            rw [show i = a' from Fin.ext hi_m, show j = a' from Fin.ext hj_m]
    rwa [oddEvenStep_of_monotone _ hw_mono]
  · have hpar : (m - 1) % 2 = q % 2 := by by_contra hnp; exact hwa (hprev hnp)
    have hwa_t : w a = true := by cases h1 : w a <;> simp [h1] at hwa; rfl
    have hwa'_f : w a' = false := by cases h2 : w a' <;> simp [hwa_t, h2] at hwa; rfl
    intro i j hij
    rw [oddEvenStep_of_sandwich hm_pos hm_le q hw_false hw_true hwa_t hwa'_f hpar i,
      oddEvenStep_of_sandwich hm_pos hm_le q hw_false hw_true hwa_t hwa'_f hpar j]
    have hij' : i.val ≤ j.val := hij
    by_cases hmi : m ≤ i.val
    · simp [hmi, le_trans hmi hij']
    · simp [hmi]

private theorem monotone_oddEvenRun_bool :
    ∀ (t p : ℕ) (b : Fin t → Bool), Monotone (oddEvenRun p t b)
  | 0, _, _ => fun i ↦ i.elim0
  | t + 1, p, b => by
    cases hb0 : b 0
    · obtain ⟨h0, htail⟩ := oddEvenRun_zero_eq_false p t hb0
      have hw := monotone_of_zero_false_tail h0
        (htail ▸ monotone_oddEvenRun_bool t (p + 1) (Fin.tail b))
      rwa [oddEvenRun_succ_right, oddEvenStep_of_monotone _ hw]
    · cases hbl : b (Fin.last t)
      · have ht_pos : 1 ≤ t := by
          by_contra ht0
          have h0eq : (0 : Fin (t + 1)) = Fin.last t := by ext; simp; omega
          rw [h0eq, hbl] at hb0; exact absurd hb0 (by decide)
        let bLo := Function.update b 0 false
        let bHi := Function.update b (Fin.last t) true
        have hLo_le : bLo ≤ b := fun i ↦ by by_cases hi : i = 0 <;> simp [bLo, hi]
        have hHi_ge : b ≤ bHi := fun i ↦ by by_cases hi : i = Fin.last t <;> simp [bHi, hi]
        let m : ℕ := (Finset.univ.filter fun i ↦ b i = false).card
        have hm_pos : 1 ≤ m :=
          Finset.card_pos.mpr ⟨Fin.last t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbl⟩⟩
        have hm_le : m ≤ t := by
          have hsub : (Finset.univ.filter fun i ↦ b i = false) ⊆ Finset.univ.erase 0 :=
            fun i hi ↦ Finset.mem_erase.mpr
              ⟨fun hi0 ↦ by simp [hi0, hb0] at hi, Finset.mem_univ i⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hcard; omega
        have hcard_bLo : (Finset.univ.filter fun i ↦ bLo i = false).card = m + 1 := by
          have hset : (Finset.univ.filter fun i ↦ bLo i = false) =
              insert 0 (Finset.univ.filter fun i ↦ b i = false) := by
            ext i; by_cases hi : i = 0 <;> simp [bLo, hi, hb0]
          rw [hset, Finset.card_insert_of_notMem (by simp [hb0])]
        have hcard_bHi : (Finset.univ.filter fun i ↦ bHi i = false).card = m - 1 := by
          have hset : (Finset.univ.filter fun i ↦ b i = false) =
              insert (Fin.last t) (Finset.univ.filter fun i ↦ bHi i = false) := by
            ext i; by_cases hi : i = Fin.last t <;> simp [bHi, hi, hbl]
          have hc := congrArg Finset.card hset
          rw [Finset.card_insert_of_notMem (by simp [bHi])] at hc; omega
        have hwLo_mono : Monotone (oddEvenRun p t bLo) := by
          obtain ⟨h0, htail⟩ := oddEvenRun_zero_eq_false p t (by simp [bLo] : bLo 0 = false)
          exact monotone_of_zero_false_tail h0
            (htail ▸ monotone_oddEvenRun_bool t (p + 1) (Fin.tail bLo))
        have hwHi_mono : Monotone (oddEvenRun p t bHi) := by
          have hbHi_last : bHi (Fin.last t) = true := by simp [bHi]
          obtain ⟨hl, hinit⟩ := oddEvenRun_last_eq_true p t hbHi_last
          exact monotone_of_last_true_init hl
            (hinit ▸ monotone_oddEvenRun_bool t p (Fin.init bHi))
        rw [oddEvenRun_succ_right]
        refine monotone_oddEvenStep_of_sandwich hm_pos hm_le (p + t) (fun i hi ↦ ?_)
          (fun i hi ↦ ?_) (fun hnp ↦ ?_)
        · have hHi_i : oddEvenRun p t bHi i = false :=
            bool_eq_false_of_monotone_card_false hwHi_mono
              (by rw [card_false_oddEvenRun, hcard_bHi]; exact hi)
          exact Bool.eq_false_iff.mpr fun hwi ↦
            absurd (hHi_i ▸ oddEvenRun_mono p t hHi_ge i) (by simp [hwi])
        · have hLo_i : oddEvenRun p t bLo i = true :=
            bool_eq_true_of_monotone_card_false hwLo_mono
              (by rw [card_false_oddEvenRun, hcard_bLo]; exact hi)
          have hle := oddEvenRun_mono p t hLo_le i
          rw [hLo_i] at hle
          cases hwi : oddEvenRun p t b i
          · rw [hwi] at hle; exact absurd (Bool.le_iff_imp.mp hle rfl) Bool.false_ne_true
          · rfl
        · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          have hw_step := oddEvenRun_succ_right p t' b
          let v := oddEvenRun p t' b
          have hpar' : (m - 1) % 2 = (p + t') % 2 := by omega
          have ha1 : (m - 1) + 1 < (t' + 1) + 1 ∧ (m - 1) % 2 = (p + t') % 2 := ⟨by omega, hpar'⟩
          have ha'1 : ¬ (m + 1 < (t' + 1) + 1 ∧ m % 2 = (p + t') % 2) := by omega
          have ha'0 : 0 < m ∧ (m - 1) % 2 = (p + t') % 2 := ⟨hm_pos, hpar'⟩
          have hL : oddEvenRun p (t' + 1) b ⟨m - 1, by omega⟩ =
              min (v ⟨m - 1, by omega⟩) (v ⟨m, by omega⟩) := by
            rw [hw_step, oddEvenStep_def, dite_eq_left ha1]; congr 2; ext; simp; omega
          have hR : oddEvenRun p (t' + 1) b ⟨m, by omega⟩ =
              max (v ⟨m - 1, by omega⟩) (v ⟨m, by omega⟩) := by
            rw [hw_step, oddEvenStep_def, dite_eq_right ha'1, dite_eq_left ha'0]
          rw [hL, hR]; exact min_le_max
      · obtain ⟨hl, hinit⟩ := oddEvenRun_last_eq_true p t hbl
        have hw := monotone_of_last_true_init hl
          (hinit ▸ monotone_oddEvenRun_bool t p (Fin.init b))
        rwa [oddEvenRun_succ_right, oddEvenStep_of_monotone _ hw]

/-- Odd-even transposition sort (`Module.oddEvenSort`) sorts every tuple
$u : \mathrm{Fin}\,t \to \alpha$ over a linear order $\alpha$ in $t$ alternating rounds. -/
theorem monotone_oddEvenSort {t : ℕ} {α : Type*} [LinearOrder α] (u : Fin t → α) :
    Monotone (oddEvenSort u) := by
  intro i j hij
  by_contra hlt
  have hgt : oddEvenSort u j < oddEvenSort u i := not_le.mp hlt
  let f : α → Bool := fun x ↦ decide (oddEvenSort u j < x)
  have hf : Monotone f := fun x y hxy ↦ by
    by_cases h : oddEvenSort u j < x <;> [simp [f, h, lt_of_lt_of_le h hxy]; simp [f, h]]
  have hmono_b := monotone_oddEvenRun_bool t 0 (f ∘ u) hij
  rw [← comp_oddEvenRun_of_monotone hf 0 t u, ← oddEvenSort_def] at hmono_b
  simp only [Function.comp_apply, f, hgt, decide_true, lt_self_iff_false, decide_false] at hmono_b
  exact absurd (Bool.le_iff_imp.mp hmono_b rfl) Bool.false_ne_true

private theorem strictMono_fin_eq_id {t : ℕ} {f : Fin t → Fin t} (hf : StrictMono f) :
    f = id := by
  funext i
  let g : Fin t → Fin t := fun j ↦ (f j.rev).rev
  have hg : StrictMono g := fun _ _ hab ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))
  have hle2 : i.rev ≤ g i.rev := hg.id_le i.rev
  dsimp only [g] at hle2; rw [Fin.rev_rev] at hle2
  exact le_antisymm (Fin.rev_le_rev.mp hle2) (hf.id_le i)

private theorem swapPerm_castSucc_lt_iff {t : ℕ} {α : Type*} [LinearOrder α]
    (p : ℕ) (u : Fin t → α) {i : Fin (t + 1)}
    (hi : ∀ k : ℕ, k + 1 < t → k % 2 = p % 2 → i.val ≠ k + 1) (x : Fin t) :
    (swapPerm p u x).castSucc < i ↔ x.castSucc < i := by
  change (swapPermFun p u x).val < i.val ↔ x.val < i.val
  dsimp only [swapPermFun]
  split_ifs with h1 hlt1 h0 hlt0
  · have hne : i.val ≠ x.val + 1 := hi x.val h1.1 h1.2; dsimp only [Fin.val_mk]; omega
  · rfl
  · have hne : i.val ≠ (x.val - 1) + 1 := hi (x.val - 1) (by omega) h0.2
    dsimp only [Fin.val_mk]; omega
  · rfl
  · rfl

/-- Given any two complete flags $F, F' \in \mathrm{Fl}_t(V)$ over a division ring $K$, there exists
a sequence $G : \mathrm{Fin}(t + 1) \to \mathrm{CompleteFlag}\,K\,t\,V$ with $G_0 = F$ and
$G_t = F'$ such that odd-numbered steps ($s + 1$ odd) preserve all subspaces except possibly odd
intermediate ranks $1 \le i < t$, and even-numbered steps ($s + 1$ even) preserve all subspaces
except possibly even intermediate ranks $1 \le i < t$. -/
theorem CompleteFlag.exists_alternating_route {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {t : ℕ} (F F' : CompleteFlag K t V) :
    ∃ G : Fin (t + 1) → CompleteFlag K t V,
      G 0 = F ∧ G (Fin.last t) = F' ∧
      (∀ s : Fin t, Odd (s.val + 1) →
        ∀ i : Fin (t + 1), ¬ (1 ≤ i.val ∧ i.val < t ∧ Odd i.val) →
          (G s.castSucc).subspace i = (G s.succ).subspace i) ∧
      (∀ s : Fin t, Even (s.val + 1) →
        ∀ i : Fin (t + 1), ¬ (1 ≤ i.val ∧ i.val < t ∧ Even i.val) →
          (G s.castSucc).subspace i = (G s.succ).subspace i) := by
  obtain ⟨b, π, hb, hb'⟩ := CompleteFlag.exists_common_basis F F'
  let τ : ℕ → Equiv.Perm (Fin t) :=
    Nat.rec (Equiv.refl (Fin t)) fun s σ ↦ σ * swapPerm s (π.symm ∘ σ)
  have hτ_run : ∀ s : ℕ, π.symm ∘ τ s = oddEvenRun 0 s π.symm := fun s ↦ by
    induction s with
    | zero => rfl
    | succ s ih =>
      have hmul : (π.symm ∘ τ (s + 1)) = (π.symm ∘ τ s) ∘ swapPerm s (π.symm ∘ τ s) := rfl
      rw [hmul, comp_swapPerm, ih, oddEvenRun_succ_right, zero_add]
  have hτ_end : τ t = π := by
    have hmono : Monotone (π.symm ∘ τ t) := by
      rw [hτ_run t, ← oddEvenSort_def]; exact monotone_oddEvenSort π.symm
    have hinj : Function.Injective (π.symm ∘ τ t) := π.symm.injective.comp (τ t).injective
    have hid : π.symm ∘ τ t = id := strictMono_fin_eq_id (hmono.strictMono_of_injective hinj)
    exact Equiv.ext fun x ↦ π.symm.injective (by simpa using congr_fun hid x)
  let G : Fin (t + 1) → CompleteFlag K t V :=
    fun k ↦ CompleteFlag.ofBasis (b.reindex (τ k.val).symm)
  have hstep_eq : ∀ (s : Fin t) (i : Fin (t + 1)),
      (∀ k : ℕ, k + 1 < t → k % 2 = s.val % 2 → i.val ≠ k + 1) →
      (G s.castSucc).subspace i = (G s.succ).subspace i := fun s i hi ↦ by
    simp only [G, CompleteFlag.ofBasis_subspace, Fin.val_castSucc, Fin.val_succ, Module.Basis.flag]
    congr 1
    let sw := swapPerm s.val (π.symm ∘ τ s.val)
    have hτ_succ : ∀ x : Fin t, (b.reindex (τ (s.val + 1)).symm) x =
        (b.reindex (τ s.val).symm) (sw x) := fun x ↦ by
      simp only [Module.Basis.reindex_apply, Equiv.symm_symm]; rfl
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : (sw (sw.symm x)).castSucc < i := by rwa [sw.apply_symm_apply]
      exact ⟨sw.symm x, (swapPerm_castSucc_lt_iff s.val (π.symm ∘ τ s.val) hi (sw.symm x)).mp hx',
        (hτ_succ (sw.symm x)).trans (congrArg _ (sw.apply_symm_apply x))⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨sw x, (swapPerm_castSucc_lt_iff s.val (π.symm ∘ τ s.val) hi x).mpr hx,
        (hτ_succ x).symm⟩
  have hG0 : G 0 = F := by
    change CompleteFlag.ofBasis (b.reindex (Equiv.refl (Fin t)).symm) = F
    simpa using hb
  refine ⟨G, hG0, by simp [G, Fin.val_last, hτ_end, hb'],
    fun s hs i hi ↦ hstep_eq s i fun k hkt _ hik ↦
      hi ⟨by omega, hik ▸ hkt, ⟨k / 2, by obtain ⟨m, hm⟩ := hs; omega⟩⟩,
    fun s hs i hi ↦ hstep_eq s i fun k hkt _ hik ↦
      hi ⟨by omega, hik ▸ hkt, ⟨(k + 1) / 2, by obtain ⟨m, hm⟩ := hs; omega⟩⟩⟩

/-- Subflag corollary of `Module.CompleteFlag.exists_alternating_route`: between any two complete
flags $F, F' \in \mathrm{Fl}_t(V)$ there is a $t$-step sequence $G_0 = F, \dots, G_t = F'$ of
complete flags whose odd-numbered steps fix $G_{\mathrm{even}}$ and whose even-numbered steps fix
$G_{\mathrm{odd}}$. -/
theorem CompleteFlag.exists_alternating_subflag_route {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {t : ℕ} (F F' : CompleteFlag K t V) :
    ∃ G : Fin (t + 1) → CompleteFlag K t V,
      G 0 = F ∧ G (Fin.last t) = F' ∧
      (∀ s : Fin t, Odd (s.val + 1) →
        CompleteFlag.evenSubflag (G s.castSucc) = CompleteFlag.evenSubflag (G s.succ)) ∧
      (∀ s : Fin t, Even (s.val + 1) →
        CompleteFlag.oddSubflag (G s.castSucc) = CompleteFlag.oddSubflag (G s.succ)) := by
  obtain ⟨G, hG0, hGt, hOdd, hEven⟩ := CompleteFlag.exists_alternating_route F F'
  refine ⟨G, hG0, hGt, fun s hs ↦ PartialFlag.ext (funext fun j ↦ ?_),
    fun s hs ↦ PartialFlag.ext (funext fun j ↦ ?_)⟩
  · rw [evenSubflag_subspace, evenSubflag_subspace]
    exact hOdd s hs (evenRankIndex t j) fun ⟨_, _, m, hm⟩ ↦ by rw [val_evenRankIndex] at hm; omega
  · rw [oddSubflag_subspace, oddSubflag_subspace]
    exact hEven s hs (oddRankIndex t j) fun ⟨_, _, m, hm⟩ ↦ by rw [val_oddRankIndex] at hm; omega

end OddEvenRouting

end Module

end Papers.arxiv_2608_03965
