mutual
  def f (n : Nat) : Nat :=
    if n == 0 then 0 else g (n - 1)
  termination_by n
  decreasing_by
    grind only [#c98c]
  def g (n : Nat) : Nat :=
    if n == 0 then 0 else f (n - 1)
  termination_by n
  decreasing_by
    grind only [#c98c]
end
