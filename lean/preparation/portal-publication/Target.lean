import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log

abbrev V600 (d : ℕ) := Fin d → Bool
abbrev G600 (d : ℕ) := Finset (Finset (V600 d))

def cube600 (d : ℕ) : G600 d :=
  Finset.univ.biUnion fun u : V600 d =>
    (Finset.univ.filter fun v : V600 d =>
      (Finset.univ.filter fun i => u i ≠ v i).card = 1).image fun v => {u,v}

def sat600 {α : Type} [DecidableEq α] (E : Finset α)
    (C : Finset (Finset α)) (F : Finset α) : Prop :=
  F ⊆ E ∧ (∀ c ∈ C, ¬ c ⊆ F) ∧
    ∀ e ∈ E, e ∉ F → ∃ c ∈ C, c ⊆ insert e F

def exact600 {α : Type} [DecidableEq α] (E : Finset α)
    (C : Finset (Finset α)) (r : ℕ) : Prop :=
  (∃ F, sat600 E C F ∧ F.card = r) ∧ ∀ F, sat600 E C F → r ≤ F.card

def copy600 {m d : ℕ} (f : V600 m → V600 d) : G600 d :=
  (cube600 m).image fun e => e.image f

def subs600 (d m : ℕ) : Finset (G600 d) :=
  (Finset.univ.filter fun f : V600 m → V600 d =>
    (∀ i j, f i = f j → i = j) ∧ copy600 f ⊆ cube600 d).image copy600

def eval600 {α : Type} [DecidableEq α] (E : Finset α)
    (C : Finset (Finset α)) : ℕ :=
  let b : ℕ := 2^E.card + 1
  let Z : ℤ := ∑ U ∈ E.powerset,
    let D := (C.filter fun c => (c ∩ U).card ≤ 1).image fun c => c \ U
    (-1 : ℤ)^U.card * (b : ℤ)^U.card *
      ∑ A ∈ D.powerset, (-1 : ℤ)^A.card * (1+(b : ℤ))^((E \ U) \ A.biUnion id).card
  E.card - Nat.log b Z.natAbs

def wishpool_target_prop : Prop :=
  ∀ d m : ℕ, 2 ≤ m → m ≤ d →
    exact600 (cube600 d) (subs600 d m) (eval600 (cube600 d) (subs600 d m))