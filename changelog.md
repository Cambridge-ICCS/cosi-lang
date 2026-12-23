# 0.4.1 (unreleased work-in-progress)
- Arrays: type `array[T]` (elements of any type, incl. nested arrays and units), literals `[a, b]`/`[]`, subscripting `xs[i]`
- Array built-ins: `len`, `sum` (keeps units), `min`, `max`, `range(start, stop, step)`, `zeros(n)`, `ones(n)`, `fill(n, x)`
- Conditional statements `if`/`elif`/`else`, at the top level and in function bodies, following PurePy's `if`/`if-else` rules: the branches' scopes are merged, so a variable declared before a conditional (`x : T`) is definitely assigned afterwards only if every branch that falls through assigns it, and using a possibly or definitely unassigned variable is an error. A branch that returns does not contribute to the scope afterwards, a function whose branches all return needs no final `return`, and statements after a conditional whose branches all return are rejected as unreachable. See `examples/conditionals.cosi`
- Standalone declarations `x : T` are now statements checked by the type checker (rather than annotations attached to the next assignment). As in PurePy, a declaration (`x : T` or `x : T = e`) cannot rebind a name already bound in the same scope (function body or module), whether declared, assigned, a parameter, imported, or declared in another branch of a conditional; built-ins (e.g. `len`) can still be shadowed. **Breaking**: a module can no longer redeclare a name it imports
- Conditional expressions `a if c else b` now also synthesise a type (when both branches have the same type), not just check against one
- `elif` is now a keyword
- Type checking without running (`cosi --check file`), with exit status of PurePy type checker: 1 for program outside syntax, 3 for ill-formed program

# 0.4.0 - cosi! (November 24, 2026)
- Renamed to cosi (COde with Scientific Intent); source files now use the `.cosi` extension
- Single `cosi` executable: `cosi` starts the REPL, `cosi file` runs a file, `cosi -i file` loads a file into the REPL (the `.cosi` extension may be omitted)
- `AffineSpace` descriptors generalised to weighted points `Affine[w]` with rational weights (`Point` = 1, `Vector` = 0, `NPoint` = -1, renamed from `DPoint`), and scalars of known value `Scalar[c]` which can be used where a `Vector` is expected, so that e.g. means and linear interpolations of points are well-typed; see `examples/affine.cosi` and `examples/linear-interp.cosi`
- Some kinds are now *open* meaning they can be extended via a class, e.g. `class _(UnitBase): hour : UnitBase`, see `examples/quantity.cosi`. The generators of a descriptor constructor `X` have kind `XBase` (`UnitBase`, `DimensionBase`, `QuantityBase`, `SpeciesBase`, `BasisBase`), and all of these are open
- **Breaking**: the generators of `Species`, `Basis` and `Quantity` (e.g. `CO2` in `Species[CO2]`) must now be declared, just as units are (`Angle` is built in)
- Python-style imports `from m import *` and `from m import x, y`, resolved relative to the importing file, including units declared in other modules (e.g. `lib/more_units.cosi`); names starting with `_` are private, and import cycles are reported
- Coherence between descriptors, e.g. `Unit[m] & Dimension[T]` is rejected; descriptions are aligned before they are combined, filling in a missing component (e.g. the dimension of an SI unit) only where it is uniquely determined
- `from_SI` converts SI units to dimensions (the inverse of `to_SI`), see `examples/demo/2-to-si.cosi`
- Trigonometric functions `sin`, `cos`, `tan` and `atan2`, which work with angles (`Quantity[Angle]`), and units `rad` and `deg`
- `&` on descriptors is associative and commutative, so the order of descriptors does not matter
- Integer division `//` and exponentiation `**`, as in Python
- Type-level exponents are exact rationals, e.g. `Unit[m^(1/2)]`
- Type application to several arguments, e.g. `const[S, T]`
- `cosi file --extract-py [output.py]` translates a program (and the modules it imports) to Python
- Identifiers may start with `_`, and `-` is no longer allowed in identifiers (previously `x-y` was a single identifier)
- Demo examples in `examples/demo` and links to examples in the README
- Prebuilt binaries are available on the releases page

# 0.3.0 beta
- `String` literals
- Exponentiation operation on floats (and their `Descriptor` analysis)
- Scientific notation accepted for floating-point literals
- `None` type (and its constructor `None`) built-in.
- `sqrt` function that is well-typed.
- Gradable booleans and conditional expressions
- `Species` and `Basis` indexed descriptors
- `Dimension` graded descriptor (akin to `Unit`) but with closed type.
- Python-style `def` function blocks with typed arguments and `return`
- Unicode identifiers (Greek and a few other symbols) allowed

# 0.2.0 - PROPL 2026 announcement (June 15, 2026)
- Pythonic syntax in types
- Typing now includes implicit types with type dependency (for resolving Float which has kind `{d : Descriptor} -> d -> Type`
- REPL `cosii`

# 0.1.0 - Initial version

- Straight line numerical code (with lambdas), Pythonic style.
- Type checking (with annotations).
Floats are graded abelian groups, graded by Descriptors which are generated by the free-abelian group over constructors names (which do not need defining and can be arbitrarily introduced, but must be guarded by Unit and Quantity constructors).
- Combinator for composing `Descriptor` values: `& : Descriptor -> Descriptor -> Descriptor` which behaves a bit like linear logic 'with' (additive conjunction).