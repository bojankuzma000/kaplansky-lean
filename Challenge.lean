module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# Kaplansky's problem and spectral isometries of complex Banach algebras

Statements based on Aznay and Chabbabi, arXiv:2611.26462v1.
The two algebras are complete, associative and unital, with unit of norm one.
No commutativity, involution, continuity of the linear map, or preservation of
inverses is assumed. The proof of each statement is in the separate Solution module.
-/

public section
set_option autoImplicit false

namespace Kaplansky
variable {A B : Type*}
  [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- A unital surjection preserving invertibility in one direction preserves squares.
Only the target must be semisimple. -/
theorem kaplansky (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T) (h1 : T 1 = 1)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) : ∀ x, T (x ^ 2) = T x ^ 2 := by sorry

/-- Theorem 1.1. A unital surjective spectral isometry is a Jordan isomorphism. -/
theorem spectral_isometry (T : A →ₗ[ℂ] B) (sa : Ring.jacobson A = ⊥)
    (sb : Ring.jacobson B = ⊥) (h1 : T 1 = 1) (hs : Function.Surjective T)
    (hi : ∀ a, spectralRadius ℂ (T a) = spectralRadius ℂ a) :
    Function.Bijective T ∧ ∀ x, T (x ^ 2) = T x ^ 2 := by sorry

/-- Corollary 1.2. Equality of spectra also forces preservation of the unit. -/
theorem spectrum_preserver (T : A →ₗ[ℂ] B)
    (sa : Ring.jacobson A = ⊥) (sb : Ring.jacobson B = ⊥)
    (hs : Function.Surjective T) (hi : ∀ a, spectrum ℂ (T a) = spectrum ℂ a) :
    T 1 = 1 ∧ Function.Bijective T ∧ ∀ x, T (x ^ 2) = T x ^ 2 := by sorry

/-- Proposition 5.2. Spectral inclusion gives a Jordan map and spectrum equality
after passage to the quotient by its closed two-sided kernel. -/
theorem proposition_5_2 (T : A →ₗ[ℂ] B) (ss : Ring.jacobson B = ⊥)
    (hs : Function.Surjective T) (h1 : T 1 = 1)
    (hi : ∀ a, spectrum ℂ (T a) ⊆ spectrum ℂ a) :
    (∀ x, T (x ^ 2) = T x ^ 2) ∧
    ∃ (I : Ideal A) (_inst : I.IsTwoSided), (∀ a, a ∈ I ↔ T a = 0) ∧ IsClosed (I : Set A) ∧
      ∀ a, spectrum ℂ (T a) = spectrum ℂ (Ideal.Quotient.mk I a) := by sorry

/-- Automatic continuity, the kernel and the Jordan identity after left normalization. -/
theorem kaplansky_normalized (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) :
    IsUnit (T 1) ∧ Continuous T ∧ IsClosed {k : A | T k = 0} ∧
    (∀ a k : A, T k = 0 → T (a * k) = 0 ∧ T (k * a) = 0) ∧
    (∀ a ∈ Ring.jacobson A, T a = 0) ∧
    (∀ x, Ring.inverse (T 1) * T (x ^ 2) = (Ring.inverse (T 1) * T x) ^ 2) := by sorry

/-- The equivalent weighted square identity before normalization. -/
theorem kaplansky_weighted (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) :
    ∀ x, T (x ^ 2) = T x * Ring.inverse (T 1) * T x := by sorry

/-- Square preservation under one-sided spectral inclusion. -/
theorem spectral_inclusion (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T) (h1 : T 1 = 1)
    (hi : ∀ a, spectrum ℂ (T a) ⊆ spectrum ℂ a) :
    ∀ x, T (x ^ 2) = T x ^ 2 := by sorry

end Kaplansky

end
