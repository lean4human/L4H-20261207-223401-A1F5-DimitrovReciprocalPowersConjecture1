import Mathlib

def wishpool_target_prop : Prop := (
∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k →
  let psi : ℕ := n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1))
  let a : ℝ := Nat.totient n
  let b : ℝ := psi
  let c : ℝ := ArithmeticFunction.sigma 1 n
  let N : ℝ := n
  let x : ℝ := a ^ k
  let y : ℝ := b ^ k
  let z : ℝ := c ^ k
  (x + y + z) * (1 / x + 1 / y + 1 / z) ≥
    (5 * (N ^ 2 - 1) ^ k + 2 * (N + 1) ^ (2 * k) + 2 * (N - 1) ^ (2 * k)) /
      (N ^ 2 - 1) ^ k
)
