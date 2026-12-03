# Guía: el topos de una red neuronal, en Lean

Jorge Navani Bautista Serrano, investigador independiente. Diciembre de 2026.

Esta guía expone la teoría en el orden de las diez sesiones del seminario. Sustituye a `ANALISIS.md`, que quedó
archivado en [historia/](historia/).

**Cómo leerla.** Cada resultado tiene cuatro capas:

1. **Intuición**, con un dibujo cuando ayuda;
2. **Enunciado** matemático;
3. **En Lean**: el enunciado tal como está en la biblioteca;
4. **Lo que NO dice**, en un recuadro.

**Garantías.**

* Cada bloque de Lean de esta guía se compara, en cada verificación, con la declaración del mismo nombre en
  `ToposIA/` (`scripts/check_docs.py`). Si un enunciado cambia, la verificación falla hasta que se actualice la guía.
* Cada nombre citado existe (`scripts/check_names.py`).
* Las figuras salen del código de Python que el oráculo contrasta con Lean (`scripts/figuras.py`). Ninguna está
  dibujada a mano.
* Ningún enunciado citado pasa de tres líneas. Los más largos se nombran y se explican, sin copiarlos.

**Prerrequisitos.** Álgebra lineal y órdenes parciales. No hace falta saber qué es un topos: se construye en las
sesiones 2 y 3. Notación y glosario: [NOTACION.md](NOTACION.md). Instalación: [INSTALAR.md](INSTALAR.md).

**Tres convenciones.**

* Una **proposición** sobre los datos es un conjunto de muestras `P ⊆ Ω`. El espacio de muestras Ω es finito.
* **Decidir** es medibilidad: `y` decide `P` cuando `P` es función de lo que ve `y`. No tiene que ver con
  computabilidad. En el lenguaje del aprendizaje automático es una sonda sin restricciones y sin error: alguna
  función de la actividad, la que sea, da `P` sin equivocarse.
* En el poset X, **arriba sabe más**: si `x ≤ y`, lo que ve `x` se calcula a partir de lo que ve `y`.

| Sesión | Tema | Módulos |
|---|---|---|
| [1](#sesión-1-qué-sabe-cada-capa) | ¿Qué sabe cada capa? Una red con ruido, todavía sin topos | `Examples` |
| [2](#sesión-2-del-grafo-al-sitio) | Del grafo al sitio: forks, el poset X, el Thm 1.2 y sus imprecisiones | `Site`, `Errata` |
| [3](#sesión-3-el-topos-de-la-red) | El topos de la red | `Site`, `NetGeneration`, `Generation` |
| [4](#sesión-4-el-funcionamiento) | El funcionamiento: pasos locales, secciones, la tang | `Functioning`, `Gluing`, `Star` |
| [5](#sesión-5-lo-que-una-capa-sabe) | Lo que una capa sabe; el funcionamiento semántico de BB | `Data`, `Logic`, `Gluing`, `SemanticFunctioning` |
| [6](#sesión-6-lógica-interna) | Lógica interna | `Internal`, `DoubleNeg` |
| [7](#sesión-7-información) | Información; Carnap y Bar-Hillel | `Entropy` … `Bridge`, `SemanticFunctioning` |
| [8](#sesión-8-simetría) | Simetría | `Invariance`, `Symmetry` |
| [9](#sesión-9-aprender-a-decidir) | Aprender a decidir | `Backprop`, `Trainable`, `Learning`, `QLL` |
| [10](#sesión-10-lo-que-no-sabemos) | Lo que no sabemos | — |

---

## Sesión 1. ¿Qué sabe cada capa?

**La red `xn`** (`ToposIA/Examples/XorNet.lean`).

![La red xn: las entradas 0 (dato) y 1 (ruido); la capa 2 calcula d xor n; la capa 3 copia d](figuras/xn_red.svg)

La red tiene dos entradas: un bit de dato `d` en la capa 0 y un bit de ruido `n` en la capa 1. La capa 2 calcula
`d xor n` y recibe de dos capas: es una **fusión** (capa convergente) con **puntas** 0 y 1. La capa 3 copia `d`.
Una muestra es el par `ω = (d, n)`, así que `Ω = Bool × Bool` tiene cuatro muestras.

```lean
abbrev xn : Γ := ofEdges 4 [(0, 2), (1, 2), (0, 3)] (by decide)
```

El ruido es **una entrada más**: una red estocástica es una red determinista con algunas entradas aleatorias. El
ruido es lo que vuelve interesante a `xn`: sin él, cada capa que depende del dato lo distingue por completo (1.5).

**La red con sus datos** es una estructura con cinco campos (`ToposIA/Data.lean`). Para cada capa se dan un espacio
de actividades, un espacio de pesos y la función de la capa; luego, los pesos entrenados y las entradas de cada
muestra:

```lean
structure Net (G : Γ) (Ω : Type*) where
  E : G.V → Type
  W : G.V → Type
  f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b
  w : ∀ b, W b
  ε : Ω → ∀ b, Input b → E b
```

**Tres definiciones.**

* **Lo que ve** una capa de una muestra es su actividad al correr la red (`obs`).
* Los **estados** de una capa son las clases de muestras que la capa no distingue: una partición de Ω (`states`).
* La capa **decide** `P` si ningún estado mezcla muestras de `P` y de `¬P`.

```lean
def Decided (y : X G) (P : Set Ω) : Prop := Graded.mixed (obs N y) P = ∅
```

Dicho sin `Graded.mixed`: dos muestras a distintos lados de `P` se ven distintas desde `y`.

```lean
theorem decided_iff_separates (y : X G) (P : Set Ω) :
    Decided N y P ↔ ∀ ω ω', ω ∈ P → ω' ∉ P → obs N y ω ≠ obs N y ω'
```

**Un cálculo a mano.** Sea `P` = «el dato es verdadero»:

```lean
def P : Set (Bool × Bool) := {ω | ω.1 = true}
```

* La capa 0 tiene dos estados, `{d = 0}` y `{d = 1}`. Ninguno mezcla, así que **decide** `P`. La capa 3 es una
  copia: también decide.
* La capa 1 (ruido) tiene los estados `{n = 0}` y `{n = 1}`. Cada uno contiene una muestra con `d = 1` y otra con
  `d = 0`, así que **no decide** `P`.
* La capa 2 (`d xor n`) tiene los estados `{(0,0), (1,1)}` y `{(0,1), (1,0)}`. Los dos mezclan, así que **no
  decide** `P`.

**El punto que falta: la tang.** Antes de la fusión hay un punto que ve las dos puntas juntas: la **tang** de la
capa 2, que se construye en la sesión 2. Su estado es el par `(d, n)` completo. En el orden que se define en la
sesión 2 queda arriba de 0, 1 y 2. El dibujo muestra qué decide cada punto (✓); la flecha baja de un punto a otro
cuando el de abajo se calcula a partir del de arriba.

![El poset X de xn coloreado: P lo deciden la tang, 0 y 3; Q = d xor n lo deciden la tang y 2](figuras/xn_X.svg)

### 1.1 La tang decide todo

**Intuición.** La tang ve las dos entradas, así que distingue las cuatro muestras.

**Enunciado.** Toda proposición `Q ⊆ Ω` es decidida por la tang de la capa 2.

```lean
theorem decided_tang (Q : Set (Bool × Bool)) :
    Decided net (tang conv_two) Q
```

> **Lo que NO dice.** No depende de la función de fusión (`xor`): la tang decide todo porque sus puntas son las dos
> entradas. En otra red, la tang de una fusión decide lo que sus puntas deciden juntas, y nada más (sesión 5,
> `states_tang`).

### 1.2 La fusión no decide el dato

**Intuición.** La capa 2 ve `d xor n`, y las muestras `(0,0)` y `(1,1)` le dan la misma actividad, 0, con datos
distintos. Esa colisión basta para no decidir; no interviene ninguna probabilidad.

**Enunciado.** La capa 0 y la tang deciden `P`; la capa 2 no.

```lean
theorem nonvacuous :
    Decided net (lpt 0) P ∧ ¬ Decided net (lpt 2) P ∧ Decided net (tang conv_two) P
```

> **Lo que NO dice.** No dice que la información «se pierda y luego se recupere». Las capas 0 y 2 son incomparables
> en X, y la tang está arriba de las dos. Lo que pasa es que **la función de fusión destruye lo que la tang sabía**.
> Nada vuelve a subir: decidir sólo se propaga hacia arriba (sesión 5) y la información sólo crece hacia arriba
> (sesión 7).

### 1.3 En números

**Intuición.** Con el ruido uniforme, `d xor n` es un cifrado de un solo uso (Shannon, 1949): ver `d xor n` no dice
nada de `d`. La información sobre el dato es `log 2` nats, es decir, un bit, donde se ve el dato, y `0` en la
fusión.

**Enunciado.** Sea `I(y ; P)` la información mutua entre los estados de `y` y la etiqueta de `P`, con la ley uniforme
en las cuatro muestras. Entonces la capa 2 está debajo de la tang, `I(0 ; P) = I(tang ; P) = log 2` e
`I(2 ; P) = 0`.

```lean
abbrev info (y : X xn) : ℝ := mutualInfo unif (states net y) (labelOf P)
```

```lean
theorem merge_destroys_information : lpt (G := xn) 2 ≤ tang conv_two ∧ info (lpt 0) = log 2 ∧
    info (tang conv_two) = log 2 ∧ info (lpt 2) = 0 ∧ 0 < log (2 : ℝ)
```

> **Lo que NO dice.** Habla de la ley uniforme y nada más. Con un ruido sesgado, `d xor n` sigue sin decidir `d`,
> pero deja pasar algo de información sobre él: `log 2 − h(1/4) ≈ 0.131` nats si la probabilidad de `n = 1` es
> `1/4`, donde `h` es la entropía binaria. Lo calcula el laboratorio de la sesión 1; no está en Lean.

### 1.4 Sinergia

**Intuición.** «`d xor n` es verdadero» es una propiedad del par: ninguna entrada sola la sabe.

**Enunciado.** Sea `Q` = «`d xor n` es verdadero». Ni la capa 0 ni la capa 1 deciden `Q`, y la tang sí.

```lean
def Q : Set (Bool × Bool) := {ω | xor ω.1 ω.2 = true}
```

```lean
theorem synergy :
    ¬ Decided net (lpt 0) Q ∧ ¬ Decided net (lpt 1) Q ∧ Decided net (tang conv_two) Q
```

> **Lo que NO dice.** No es un fenómeno nuevo: es el ejemplo canónico de **sinergia** en la descomposición de la
> información de Williams y Beer (2010).

### 1.5 ¿Y en una red real?

**Intuición.** Decidir es exacto: basta una colisión para no decidir. Eso tiene dos extremos triviales.

* **Sin colisiones, todo se decide.** Una capa que distingue todas las muestras decide toda proposición. Es la
  situación habitual de una red determinista con actividades reales en un conjunto finito de entradas distintas:
  con pesos genéricos y activaciones estrictamente monótonas, como tanh, dos entradas distintas no dan la misma
  actividad.
* **Con ruido de soporte completo, nada se decide.** Si a la actividad se le suma un ruido gaussiano, cualquier
  actividad es posible desde cualquier dato, y ninguna proposición no trivial sobre el dato queda decidida. Esto
  queda fuera de la biblioteca, donde Ω es finito.

Lo interesante está en medio: actividades discretas o cuantizadas, ruido finito o acotado, y estados agrupados
(k-medias; `decided_of_coarsening`, sesión 5). Con un ruido acotado, por ejemplo una perturbación de tamaño `ε` de
la entrada, decidir `P` es separar con margen: ninguna entrada perturbada de `P` se ve igual que una de `¬P`.

**Enunciado.** Si `y` distingue todas las muestras, `y` decide toda proposición. En `xn`, la tang distingue las
cuatro muestras (`XorNet.tang_injective`), y por eso decide todo (1.1).

```lean
theorem decided_of_injective {y : X G} (h : Function.Injective (obs N y)) (P : Set Ω) :
    Decided N y P
```

> **Lo que NO dice.** No dice que las redes reales sean inyectivas: con ReLU puede haber colisiones, en las zonas en
> que todas las neuronas de una capa se apagan. Dice que, sin colisiones en los datos que uno tiene, decidir ya no
> distingue nada. La información (sesión 7) tiene el mismo problema: en una red determinista, la información mutua
> entre la entrada y una capa es constante si los datos son discretos e infinita si son continuos, y los
> estimadores por cubetas miden en realidad el agrupamiento (Saxe et al. 2018; Goldfeld et al. 2019).

**Ejercicio estrella.** Los estados de cada capa de `xn`, a mano y en Lean.

**Lecturas.** Sondas: Alain y Bengio (2016); Belinkov (2022). Sinergia: Williams y Beer (2010). El debate sobre el
plano de información: Tishby y Zaslavsky (2015); Saxe et al. (2018); Goldfeld et al. (2019).

---

## Sesión 2. Del grafo al sitio

### 2.1 El grafo con forks

**Intuición.** En cada fusión `a` con puntas `a′, a″, …` se insertan dos puntos nuevos: la **estrella** `A★`, que
reúne a las puntas, y la **tang** `A`, que queda arriba de la estrella y de la fusión. Las aristas de las puntas
hacia `a` se sustituyen por este fork. En el grafo resultante Γ̄, las flechas son `A → A★`, `A★ → a′` y `A → a`, más las
aristas de Γ que no llegan a una fusión. Una flecha baja en el orden.

![Γ̄ de xn: la tang A₂ arriba de la estrella A★₂ y de la capa 2; la estrella arriba de las puntas 0 y 1](figuras/xn_fork.svg)

**Enunciado.** Γ̄ no tiene ciclos: si hay caminos `u ⇝ v` y `v ⇝ u`, entonces `u = v`. Por eso «hay un camino
`y ⇝ x`» es un orden parcial: `x ≤ y`.

```lean
theorem acyclic {u v : Fork G} (h₁ : Fork.Reach u v) (h₂ : Fork.Reach v u) : u = v
```

> **Lo que NO dice.** Entre dos puntos puede haber varios caminos. En el bloque residual `res` (abajo) hay dos de la
> estrella a la capa 2. El orden sólo registra que hay alguno; la categoría libre los distinguiría (2.3).

**El poset X.** Es Γ̄ sin las estrellas, con el orden heredado. Se dibuja con su diagrama de Hasse: una flecha por
cada par `x < y` sin nada en medio.

![X de res: arriba A₃ y la entrada 0; debajo 3 y 1; abajo 2](figuras/res_X.svg)

### 2.2 El Thm 1.2 de BB, en su lectura correcta

**Intuición.** Arriba de todo sólo puede haber entradas y tangs, y abajo de todo, sólo salidas y puntas.

**Enunciado.** Los elementos maximales de X son entradas o tangs. Los minimales son salidas o puntas. Si un punto
está cubierto por dos puntos distintos, es una punta.

```lean
theorem isMax_cases {x : X G} (hx : IsMax x) :
    (∃ a, x.1 = .orig a ∧ Input a) ∨ ∃ a h, x.1 = .tang a h
```

```lean
theorem isMin_cases {x : X G} (hx : IsMin x) : ∃ a, x.1 = .orig a ∧ (Output a ∨ Tip a)
```

```lean
theorem divergence {x y z : X G} (hy : x ⋖ y) (hz : x ⋖ z) :
    y = z ∨ ∃ a, x.1 = .orig a ∧ Tip a
```

> **Lo que NO dice.** No toda entrada es maximal: una entrada que es punta queda debajo de su tang. En `xn`, las
> entradas 0 y 1 están debajo de `A₂`. Tampoco toda punta es minimal: la entrada 0 alimenta también a su copia 3,
> que queda debajo de ella (`XorNet.input_tip_not_extremal`). Lo recíproco vale para las salidas (`output_isMin`),
> para las tangs (`tang_isMax`) y para las entradas que no son puntas (`input_isMax`).

### 2.3 Imprecisiones de BB §1, con demostración (`ToposIA/Errata.lean`)

La red de prueba es el bloque residual `res`, `0 → 1 → 2 → 3` con el atajo `1 → 3`. La capa 3 es una fusión con
puntas 1 y 2.

![La red res](figuras/res_red.svg)

![Γ̄ de res](figuras/res_fork.svg)

| Lo que dice BB | Qué pasa | Teorema |
|---|---|---|
| `C` es la categoría libre de Γ̄ y es un orden parcial | la categoría libre no es delgada: hay dos caminos distintos de `A₃` a la capa 2 | `not_thin` |
| §1.3: en `A★` y en `A` «ponemos el producto» de las actividades entrantes, con las proyecciones como restricciones | en el orden parcial eso no es una pregavilla: los dos caminos `A₃ → 1 → 2` y `A₃ → 2` obligan a `proj₂ = f₂ ∘ proj₁` en todo el producto, y con `Bool × Bool` y `f₂ = id` es falso | `product_not_functorial_bool` |
| Thm 1.2: las puntas y las tangs están unidas por una flecha irreducible | la punta 2 está debajo de la punta 1, así que `2 < A₃` no es una cubierta | `not_irreducible` |
| Thm 1.2: X está hecho de árboles unidos en puntos minimales | la entrada 0 y la tang `A₃` son maximales y comparten el punto 1, que no es minimal | `not_joined_minimal` |

```lean
theorem not_thin : ¬ Subsingleton (Quiver.Path A₃.1 x₂.1)
```

```lean
theorem not_irreducible : Tip (G := res) 2 ∧ ¬ x₂ ⋖ A₃
```

```lean
theorem not_joined_minimal :
    IsMax x₀ ∧ IsMax A₃ ∧ x₀ ≠ A₃ ∧ x₁ ≤ x₀ ∧ x₁ ≤ A₃ ∧ ¬ IsMin x₁
```

El enunciado de `product_not_functorial_bool` ocupa seis líneas, porque nombra las tres identificaciones
`F(A₃) ≃ Bool × Bool`, `F(1) ≃ Bool` y `F(2) ≃ Bool`. Dice: **no existe** una pregavilla `F` en X con esas
identificaciones cuyas restricciones de `A₃` a 1 y de `A₃` a 2 sean las dos proyecciones y cuya restricción de 1 a
2 sea la identidad.

> **Lo que NO dice.** No dice que el marco de BB esté mal. La lectura como orden parcial, que es la que usa la
> biblioteca, hace verdaderos los enunciados que importan, y la sesión 4 pone en la tang los pasos locales en lugar
> del producto. Son imprecisiones de redacción, cada una con un contraejemplo de cuatro capas.

**Ejercicio estrella.** El Γ̄ de un bloque residual, construido con `ofEdges` y comprobado con `decide`.

---

## Sesión 3. El topos de la red

### 3.1 La topología J

**Intuición.** En el poset C (con las estrellas), una familia de flechas hacia un punto «lo cubre» cuando basta
para conocerlo. Sólo hay cubiertas no triviales en las estrellas: `A★` queda cubierta por sus puntas. Una gavilla
para J es entonces una pregavilla cuyo valor en `A★` es exactamente el de las familias compatibles en las puntas.

```lean
def J : GrothendieckTopology (Fork G)
```

### 3.2 Tres caras del mismo topos

**Enunciado.** Las gavillas en el sitio `(C, J)` son las pregavillas en X (BB, Prop. 1.1 (iii)), que son las
gavillas en X con la topología de Alexandrov inferior, cuyos abiertos son los conjuntos inferiores (BB, Prop. 1.2).
El **topos de la red** es `Sh(X)`.

```lean
def cor_1 : Sheaf (J G) (Type) ≌ ((X G)ᵒᵖ ⥤ Type)
```

```lean
def cor_2 : Sheaf (J G) (Type) ≌ Sheaf (Opens.grothendieckTopology (XTop G)) (Type)
```

> **Lo que NO dice.** No transporta la lógica. Los valores de verdad de la sesión 6 se calculan en las pregavillas
> en X. La equivalencia preserva el objeto terminal y sus subobjetos, pero esa transferencia no está formalizada.

### 3.3 J es la topología generada por los forks

**Intuición.** J es la topología más pequeña en la que cada estrella queda cubierta por sus puntas. Caramello y
Lafforgue dan una fórmula cerrada para la topología generada: una criba cubre si y sólo si la criba máxima es la
única criba cerrada que la contiene.

**Enunciado.** J es la topología generada por la familia `J0` (las cribas máximas y las de los forks). Una criba
`S` cubre si y sólo si la criba total es la única criba `J0`-cerrada que contiene a `S` (C–L, Thm III.1.5).

```lean
theorem J_eq_gen : Γ.J G = Generation.gen (J0_stable (G := G))
```

```lean
theorem mem_J_iff {U : Fork G} (S : Sieve U) :
    S ∈ Γ.J G U ↔ ∀ T : Sieve U, S ≤ T → Generation.IsClosed (J0 G) T → T = ⊤
```

> **Lo que NO dice.** Nada sobre teorías ni demostrabilidad. Que la demostrabilidad en una teoría cociente sea
> pertenecer a una topología generada (C–L, Cor. III.3.2) es contexto; aquí sólo está la fórmula cerrada.

**Ejercicio estrella.** Los valores de verdad de un poset de tres puntos.

---

## Sesión 4. El funcionamiento

### 4.1 Pasos hacia adelante locales

**Intuición.** En un punto `y`, un **paso local** es una asignación de actividades a las capas debajo de `y` que
cumple la ecuación de cada capa calculada dentro de `↓y`. Las capas de arriba de `↓y` quedan libres. Restringir es
olvidar capas, así que la funtorialidad es inmediata.

```lean
def Loc (y : X G) : Type :=
  {ξ : ∀ b : Lay y, E b.1 //
    ∀ (b : Lay y) (h : Inner y b.1), ξ b = f b.1 (w b.1) fun b' => ξ ⟨b'.1, h.2 b'.1 b'.2⟩}
```

La pregavilla de funcionamiento `X^w` asigna a cada `y` el conjunto `Loc(y)` (`Xw`).

### 4.2 Las secciones globales son los pasos hacia adelante

**Enunciado.** Dadas las actividades de las entradas, hay exactamente una sección global de `X^w` con esas
entradas. El paso hacia adelante que deriva el Lema 1.1 de BB (`fwd`) es una de ellas.

```lean
theorem section_input_unique (ε : ∀ b, Input b → E b) :
    ∃! s : (Xw f w).sections, inputs s = ε
```

```lean
theorem fwd_section : ∃! s : (Xw f w).sections, val s = fwd f w
```

> **Lo que NO dice.** Nada sobre continuidad ni derivadas: eso es la sesión 9.

### 4.3 El estado de una capa es su actividad

**Enunciado.** En una capa ordinaria `b`, un paso local queda determinado por la actividad de `b`. Por eso dos
muestras tienen el mismo estado en `b` si y sólo si producen la misma actividad en `b`.

```lean
theorem Loc.ext_layer {b : G.V} {s s' : Loc f w (lpt b)}
    (h : s.1 ⟨b, le_rfl⟩ = s'.1 ⟨b, le_rfl⟩) : s = s'
```

```lean
theorem states_layer (b : G.V) (ω ω' : Ω) :
    states N (lpt b) ω ω' ↔ val (run N ω) b = val (run N ω') b
```

### 4.4 La tang: determinada por sus puntas, pero no es su límite

**Intuición.** Un paso local en la tang queda determinado por lo que hace en las puntas. Pero no toda familia
compatible de las puntas viene de la tang: si una punta se calcula a partir de otra, la tang impone esa ecuación y
las familias compatibles no.

**Enunciado.** (a) Dos pasos locales en la tang que coinciden en cada punta son iguales. (b) En la red `tn`, la
familia «la punta 2 vale verdadero y la punta 0 vale falso» no viene de ningún paso local en la tang de 3.

```lean
theorem Loc.ext_tang {a : G.V} (h : Conv a) {s s' : Loc f w (tang h)}
    (ht : ∀ x (e : G.adj x a), s.res (tip_le_tang h e) = s'.res (tip_le_tang h e)) : s = s'
```

![La red tn: 1 copia a 0; la capa 2 calcula 0 ∧ 1 y es a la vez fusión y punta de 3](figuras/tn_red.svg)

En `tn`, la capa 1 copia a la capa 0 y la capa 2 calcula `0 ∧ 1`. La capa 3 es una fusión con puntas 0 y 2.
Dentro de la tang de 3, la capa 2 está obligada a valer `0 ∧ 1 = 0 ∧ 0`, y `verdadero ≠ falso ∧ falso`.

```lean
theorem tang_not_limit :
    ¬ ∃ s : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (tang conv_three),
        s.res two_le_tang = tipTwoPass ∧ s.res zero_le_tang = tipZeroPass
```

![Γ̄ de tn: dos forks; la estrella A★₃ tiene puntas 0 y 2](figuras/tn_fork.svg)

> **Lo que NO dice.** La tang no es «el producto» ni «el límite» de sus puntas, contra una lectura de BB §1.3. La
> tang es la fusión con sus ecuaciones; el límite desnudo vive en la estrella (4.5).

### 4.5 La gavilla en la estrella

**Enunciado.** La pregavilla `X^w` se extiende de manera única a una gavilla `S` en `(C, J)` (`activitySheaf`). Para
**toda** gavilla en `(C, J)`, una sección en `A★` es lo mismo que una familia compatible de secciones en las puntas
(`sheaf_star`; su enunciado ocupa cuatro líneas). En la gavilla de actividad, la restricción `S(A) → S(A★)` es
inyectiva, y en `tn` no es sobreyectiva.

```lean
theorem tang_to_star_injective {a : G.V} (h : Conv a) :
    Function.Injective ((activitySheaf f w).obj.map (homOfLE (star_le_tang h)).op)
```

```lean
theorem tang_to_star_not_surjective :
    ¬ Function.Surjective ((activitySheaf (G := tn) (E := fun _ => Bool) f (fun _ => ())).obj.map
      (homOfLE (star_le_tang conv_three)).op)
```

> **Lo que NO dice.** No dice que la estrella sobre: el fork separa dos cosas distintas. `A★` es el límite desnudo
> sobre las puntas, y `A` es ese límite recortado por las ecuaciones entre las puntas. La gavilla ve las dos.

**Ejercicio estrella.** Otra red en la que la tang no sea el límite de sus puntas.

---

## Sesión 5. Lo que una capa sabe

**De dónde viene.** BB llaman **funcionamiento semántico** a un cociente de las actividades de cada capa, con un mapa
que manda cada clase a una teoría, y en sus experimentos ese cociente sale de neuronas que saturan en pocos valores
(§2.3, p. 34). Los estados de esta sesión son ese cociente en su forma más fina, y «la actividad predice `P`» quiere
decir que `P` es decidida en el estado de la muestra. BB dejaron el funcionamiento semántico como definición, sin
teoremas; las secciones 5.6 a 5.9 lo demuestran sobre datos (`ToposIA/SemanticFunctioning.lean`).

### 5.1 Los observables forman un cono; los estados se hacen más gruesos hacia abajo

**Enunciado.** Si `x ≤ y`, lo que ve `x` es la restricción de lo que ve `y`. Por lo tanto, la partición en estados
de `y` es más fina que la de `x`.

```lean
theorem obs_res {x y : X G} (h : x ≤ y) (ω : Ω) : obs N x ω = (obs N y ω).res h
```

```lean
theorem states_mono {x y : X G} (h : x ≤ y) : states N y ≤ states N x
```

### 5.2 Decidir sube

**Enunciado.** Si `x ≤ y` y `x` decide `P`, entonces `y` decide `P`. Decidir es medibilidad: `P` es la preimagen
de algo bajo lo que ve `y`.

```lean
theorem decided_mono {x y : X G} (h : x ≤ y) {P : Set Ω} (hx : Decided N x P) :
    Decided N y P
```

```lean
theorem decided_iff_preimage (y : X G) (P : Set Ω) :
    Decided N y P ↔ ∃ S, P = obs N y ⁻¹' S
```

### 5.3 Una pregavilla de álgebras booleanas

**Intuición.** Lo que decide un punto es cerrado bajo complementos, uniones e intersecciones: es la lógica
clásica de lo que el punto sabe.

**Enunciado.** En cada `y`, las proposiciones decididas forman una subálgebra booleana de `𝒫(Ω)`, y esa
subálgebra crece hacia arriba.

```lean
def decidedAlgebra (y : X G) : BooleanSubalgebra (Set Ω)
```

```lean
theorem decidedAlgebra_mono : Monotone (decidedAlgebra N)
```

> **Lo que NO dice.** La lógica de cada punto es clásica en lo que decide, pero la lógica del topos no es
> booleana (sesión 6). Son dos cosas distintas.

### 5.4 El pegado en las fusiones

**Enunciado.** Dos muestras tienen el mismo estado en la tang si y sólo si tienen el mismo estado en cada punta:
lo que sabe la tang es lo que saben sus puntas juntas.

```lean
theorem states_tang {a : G.V} (h : Conv a) (ω ω' : Ω) :
    states N (tang h) ω ω' ↔ ∀ x, G.adj x a → states N (lpt x) ω ω'
```

### 5.5 Agrupar sólo puede decidir menos

**Enunciado.** Si se agrupan los estados de `y` con cualquier función `g` de lo que ve `y` (por ejemplo,
k-medias) y los grupos no mezclan `P`, entonces `y` decide `P`.

```lean
theorem decided_of_coarsening {y : X G} {S : Type*} (g : Loc N.f N.w y → S) {P : Set Ω}
    (h : Graded.mixed (g ∘ obs N y) P = ∅) : Decided N y P
```

> **Lo que NO dice.** No dice que los agrupamientos sean monótonos: si cada capa se agrupa por separado, lo que
> deciden los grupos de `x` puede no decidirlo los grupos de `y ≥ x`. Lo único seguro es la dirección del
> enunciado: lo que deciden los grupos de una capa lo decide la capa. Los estimadores de información por cubetas
> trabajan con agrupamientos así, y por eso miden agrupamiento más que información (Goldfeld et al. 2019).

### 5.6 La teoría que expresa un punto

**Intuición.** Una radióloga frente a una placa de tórax no ve al paciente, ve la placa. Puede afirmar con
certeza lo que la placa determina («hay una sombra en el lóbulo superior derecho»), pero no «el paciente fuma»,
aunque sea verdad. Un punto `y` de la red está en la misma situación frente a una muestra `ω`: ve su estado. La
**teoría que expresa** `y` en `ω` son las proposiciones que `y` decide y que son verdaderas en `ω`.

**Enunciado.** `P` está en la teoría de `y` en `ω` si y sólo si `y` decide `P` y `P` contiene el estado de `ω`.
Así, todo lo que la teoría afirma es verdadero en `ω`, y el estado es su afirmación más fuerte. La teoría depende
sólo del estado (`theory_congr`): es el mapa `S_U` de BB, de las clases de actividad a las teorías. Y es completa
en su lenguaje: de una proposición decidida y su negación, exactamente una está en la teoría
(`compl_mem_theory_iff`).

```lean
def theory (y : X G) (ω : Ω) : Set (Set Ω) := {P | Decided N y P ∧ ω ∈ P}
```

```lean
theorem mem_theory_iff {y : X G} {ω : Ω} {P : Set Ω} :
    P ∈ theory N y ω ↔ Decided N y P ∧ state N y ω ⊆ P
```

**La coherencia (3.24), exacta.** Lo que expresa un punto de abajo es lo que expresa uno de arriba, restringido al
lenguaje del de abajo. BB la comprobaron en redes pequeñas «sólo aproximadamente, es decir, con alta probabilidad»
(p. 58). Con los estados exactos es una identidad.

```lean
theorem theory_coherent {x y : X G} (h : x ≤ y) (ω : Ω) :
    theory N x ω = theory N y ω ∩ {P | Decided N x P}
```

**El acuerdo.** BB distinguen dos variedades del gato, una dinámica y una lógica, y escriben que «sólo el acuerdo
merece de verdad llamarse semántica» (p. 59). Sobre datos, la variedad lógica de `P` en `y`, es decir, las
muestras cuya teoría afirma `P`, coincide con `P` si y sólo si `y` decide `P`.

```lean
theorem agreement_iff (y : X G) (P : Set Ω) : {ω | P ∈ theory N y ω} = P ↔ Decided N y P
```

> **Lo que NO dice.** La coherencia es exacta porque los estados son el cociente exacto de las actividades. Con
> neuronas reales, BB agrupan actividades que saturan en pocos valores, y entonces la coherencia es aproximada: su
> versión cuantitativa es la verdad graduada (`truth_monotone`). Tampoco dice que una sonda de capacidad acotada
> encuentre la teoría: decidir es medibilidad (sesión 7.3).

### 5.7 La información lógica cruda

**Intuición.** Un examen con varias preguntas: «¿es un gato?», «¿es de día?». Son las decisiones que se le piden a
la red. Para cada muestra se cuenta qué fracción de las preguntas sabe contestar el punto con certeza, y se
promedia sobre las muestras. Es la **información lógica cruda** que BB esbozan en la p. 34, sin teoremas.

**Enunciado.** Si la ley `μ` suma 1, la información cruda es el promedio de las verdades graduadas de las
decisiones pedidas. Crece hacia arriba (`crudeInfo_monotone`). Si la ley carga todas las muestras, vale 1 si y
sólo si el punto decide todas las preguntas.

```lean
theorem crudeInfo_eq (h1 : ∑ ω, μ ω = 1) (y : X G) (D : Finset (Set Ω)) :
    crudeInfo N μ y D = (∑ P ∈ D, Graded.truth (obs N y) (w := μ) P) / D.card
```

```lean
theorem crudeInfo_eq_one_iff (hμ : ∀ ω, 0 < μ ω) (h1 : ∑ ω, μ ω = 1) (y : X G)
    {D : Finset (Set Ω)} (hD : D.Nonempty) :
    crudeInfo N μ y D = 1 ↔ ∀ P ∈ D, Decided N y P
```

> **Lo que NO dice.** «Saber contestar» no es «contestar bien»: el estado de `ω` predice `P` (`predicts`) cuando
> está dentro de `P` o dentro de `¬P`, y entonces *alguna* función de la actividad contesta sin error. No dice que
> la red use esa función.

### 5.8 La variedad del gato de una salida

**Intuición.** BB llaman **variedad del gato** (*cat's manifold*, (3.1)–(3.4), pp. 45–46) al conjunto de entradas
en las que la salida dice «gato». Es una proposición sobre lo que ve la salida, leída en las entradas.

**Enunciado.** Una proposición sobre lo que ve el punto `o` la decide todo punto `y ≥ o`: la salida misma, y todos
los puntos de arriba, hasta las entradas.

```lean
theorem decided_of_output {o y : X G} (h : o ≤ y) (S : Set (Loc N.f N.w o)) :
    Decided N y (obs N o ⁻¹' S)
```

En la red `xn` de la sesión 1, la fusión (la capa 2) calcula «`d xor n`», así que lo decide; por `decided_mono`
también lo decide la tang. Ninguna entrada lo decide por separado (`synergy`).

```lean
theorem decided_merge : Decided net (lpt (G := xn) 2) Q
```

> **Lo que NO dice.** Aquí la variedad del gato es un conjunto de muestras, no una variedad en el sentido
> geométrico. La versión de BB con capas terminales añadidas está en `BB/CatManifold.lean`.

### 5.9 Lo que viaja entre dos puntos

**Intuición.** Traducir un texto a un idioma con menos palabras y luego de regreso: sobrevive al viaje justo lo que
el idioma pobre puede decir. Si `x ≤ y`, el lenguaje de `x` es el pobre.

**Enunciado.** Sean `x ≤ y`. Empujar una proposición `P` de `y` a `x` (la imagen a lo largo de la restricción, el
`λ` de BB) y volver a las muestras da la **saturación** de `P` en `x` (`sat`): las muestras cuyo estado en `x`
toca `P`. El viaje regresa `P` si y sólo si `x` decide `P`. En la otra dirección no se pierde nada: entre
actividades realizadas, la restricción es sobreyectiva y `λ ∘ τ′ = Id`, que es la hipótesis fuerte (2.30) del
Thm 2.1 de BB (`image_preimage_realized`).

```lean
theorem travels_iff {x y : X G} (h : x ≤ y) (P : Set Ω) :
    obs N x ⁻¹' (Loc.res h '' (obs N y '' P)) = P ↔ Decided N x P
```

**El condicionamiento.** BB condicionan una teoría `T` por una proposición `Q` con la implicación: `T|Q = (Q ⇒ T)`,
que en el caso booleano es `¬Q ∪ T` (def. 3.1, p. 53). Condicionar es una acción (Prop 3.1, `CBH.cond_inter`) que
preserva las teorías que excluyen `P` (Prop 3.2, `CBH.cond_subset_compl`). En la lectura de BB sobre datos,
`π^★ = λ` es la saturación y `π_★ = τ′` es la inclusión del lenguaje de `x` en el de `y` (BB, p. 51: `π^★` es la
imagen directa y `π_★` la inversa). La identidad que usan las pruebas del Thm 3.1 y del Lema 3.4,
`π^★(π_★Q ⇒ T) = Q ⇒ π^★T`, vale: saturar en `x` conmuta con condicionar por una proposición que `x` decide.

```lean
theorem sat_cond {x : X G} {Q : Set Ω} (hQ : Decided N x Q) (T : Set Ω) :
    sat N x (CBH.cond T Q) = CBH.cond (sat N x T) Q
```

**Una imprecisión de BB: la naturalidad (3.16).** BB enuncian (3.16), `(π^★Q).T = π^★[Q.π_★T]`, bajo su hipótesis
fuerte `π^★π_★ = Id` (p. 55). Sobre datos la hipótesis fuerte vale siempre. Pero (3.16) vale para todas las
teorías decididas en `x` si y sólo si `x` decide `Q`: lo que hace falta es `π_★π^★Q = Q`.

```lean
theorem cond_natural_iff (x : X G) (Q : Set Ω) :
    (∀ T, Decided N x T → CBH.cond T (sat N x Q) = sat N x (CBH.cond T Q)) ↔ Decided N x Q
```

> **Lo que NO dice.** El hueco no es un efecto de los datos. En el modelo del Lema 2.4 de BB (`λ` es la imagen
> directa y `τ′` la inversa), que cumple la hipótesis fuerte, (3.16) falla en general
> (`Propagation.eq_3_16_model_false`, en `BB/Propagation.lean`). Con la hipótesis fuerte, basta además con que `λ`
> preserve `⇒` (`Propagation.eq_3_16`), y BB sólo lo afirman para las fibraciones de grupoides (Thm 2.1).

**Ejercicio estrella.** `decided_of_coarsening` con k-medias.

---

## Sesión 6. Lógica interna

### 6.1 Los valores de verdad son conjuntos inferiores

**Enunciado.** Los subobjetos del objeto terminal, que son los valores de verdad globales del topos, son los
conjuntos inferiores de X.

```lean
def truthEquiv : Subfunctor (one G) ≃o LowerSet (X G)
```

### 6.2 «Algún estado está mezclado» = «no decide»

**Intuición.** Los datos forman un subobjeto `D` de `X^w`. Los estados mezclados forman `M_P = D_P ⊓ D_¬P`. La
verdad de «existe un estado mezclado» es el conjunto de puntos donde lo hay.

**Enunciado.** El valor de verdad de `∃ s, s está mezclado` es el conjunto de puntos que no deciden `P`. El topos
fuerza `¬∃ s mezclado` en `y` si y sólo si todo punto minimal debajo de `y` decide `P`.

```lean
theorem exists_mixed_eq_undecided (P : Set Ω) :
    existsTruth (mixedStates N P) = undecided N P
```

```lean
theorem forces_not_mixed_iff (P : Set Ω) (y : X G) :
    y ∈ (existsTruth (mixedStates N P))ᶜ ↔ ∀ m ≤ y, IsMin m → Decided N m P
```

### 6.3 El tercero excluido falla, y no por los datos

**Enunciado.** En cualquier orden parcial con dos puntos `x < y`, el conjunto inferior `↓x` cumple que
`↓x ∨ ¬↓x` es falso en `y`.

```lean
theorem notMem_sup_compl_Iic {x y : α} (h : x < y) : y ∉ LowerSet.Iic x ⊔ (LowerSet.Iic x)ᶜ
```

> **Lo que NO dice.** No dice nada de redes ni de datos: falla en todo poset con dos puntos comparables. El ejemplo
> `XorNet.excluded_middle_fails` es una instancia y sólo muestra que «`P` no está decidida» no es ni `⊥` ni `⊤`.

### 6.4 La sombra clásica vive en los puntos minimales

**Enunciado** (Caicedo, en un poset finito). `x ∈ ¬¬U` si y sólo si todo punto minimal debajo de `x` está en `U`.
Los valores de verdad regulares (`¬¬U = U`) corresponden a los subconjuntos de los puntos minimales, que son
salidas o puntas (Thm 1.2).

```lean
theorem mem_compl_compl_iff [WellFoundedLT α] (U : LowerSet α) (x : α) :
    x ∈ Uᶜᶜ ↔ ∀ m ≤ x, IsMin m → m ∈ U
```

```lean
def regularEquiv [WellFoundedLT α] :
    {U : LowerSet α // Uᶜᶜ = U} ≃o Set {m : α // IsMin m}
```

**Ejercicio estrella.** El tercero excluido en un poset cualquiera.

---

## Sesión 7. Información

Con una ley `p` en las muestras, cada partición tiene una entropía de Shannon (logaritmo natural).

### 7.1 La entropía crece hacia arriba

**Enunciado.** Refinar una partición no baja su entropía. Por lo tanto, si `x ≤ y`, `H(x) ≤ H(y)`.

```lean
theorem Hs_antitone {p : Ω → ℝ} (hp : IsLaw p) {r s : Setoid Ω} (h : r ≤ s) : Hs p s ≤ Hs p r
```

```lean
theorem entropy_monotone {p : Ω → ℝ} (hp : IsLaw p) {x y : X G} (h : x ≤ y) :
    Hs p (states N x) ≤ Hs p (states N y)
```

### 7.2 La regla de la cadena es un cociclo

**Enunciado.** `H(x, y) = H(x) + x.H(y)`, donde `x.H(y)` promedia, sobre los estados de `x`, la entropía de `y`
condicionada (Baudot–Bennequin; Vigneaux).

```lean
theorem network_cocycle {p : Ω → ℝ} (hp : IsLaw p) (x y : X G) :
    Hs p (states N x ⊓ states N y) =
      Hs p (states N x) + act p (states N x) fun q => Hs q (states N y)
```

### 7.3 Procesamiento de datos a lo largo de la red

**Enunciado.** Para cualquier etiqueta `L`, si `x ≤ y`, entonces `I(x ; L) ≤ I(y ; L)`.

```lean
theorem mutualInfo_monotone {p : Ω → ℝ} (hp : IsLaw p) (L : Setoid Ω) {x y : X G} (h : x ≤ y) :
    mutualInfo p (states N x) L ≤ mutualInfo p (states N y) L
```

> **Lo que NO dice.** La información de Shannon mide lo que está disponible, no lo que es fácil de extraer. Con un
> observador acotado, por ejemplo un clasificador lineal, una capa de abajo puede volver *utilizable* lo que la de
> arriba sólo tenía enredado: el cómputo crea información utilizable, y entonces la monotonía deja de valer (Xu et
> al. 2020). Por la misma razón, una sonda sin restricciones sólo encuentra en una capa lo que ya estaba en la
> entrada (Pimentel et al. 2020).

### 7.4 Decidir es tener información completa

**Enunciado.** Si `y` decide `P`, entonces `I(y ; P) = H(P)`. Si además la ley carga todas las muestras, vale el
recíproco.

```lean
theorem mutualInfo_of_decided {p : Ω → ℝ} (hp : IsLaw p) {y : X G} {P : Set Ω}
    (hd : Decided N y P) :
    mutualInfo p (states N y) (labelOf P) = Hs p (labelOf P)
```

```lean
theorem decided_iff_mutualInfo {p : Ω → ℝ} (hp : IsLaw p) (hpos : ∀ ω, 0 < p ω) (y : X G)
    (P : Set Ω) :
    Decided N y P ↔ mutualInfo p (states N y) (labelOf P) = Hs p (labelOf P)
```

> **Lo que NO dice.** Sin soporte completo, el recíproco puede fallar: una muestra de masa cero puede compartir
> estado con muestras del otro lado sin costo de información. El contraejemplo es el ejercicio estrella; no está en
> Lean.

### 7.5 En una fusión de dos ramas

`entropy_tang_two` y `mutualInfo_tang` (cinco y seis líneas). La entropía de la tang es `H(t₁) + t₁.H(t₂)`, la
regla de la cadena en las dos ramas. Su información sobre cualquier etiqueta es la de las dos ramas **juntas**, y es
al menos la de cada una. Ahí vive la sinergia de la sesión 1.

### 7.6 La mitad fácil de Vigneaux

`network_entropy_class_ne_zero` (cinco líneas): en la estructura de información generada por las particiones de la
red, la entropía no es un coborde en cuanto algún punto tiene entropía positiva.

> **Lo que NO dice.** Como la estructura contiene la partición trivial, todo coborde se anula, y el enunciado sólo
> dice `H ≠ 0`. El contenido real de la teoría, que `H¹` está generado por `H`, **no** está demostrado.

### 7.7 Carnap y Bar-Hillel

**De dónde viene.** Carnap y Bar-Hillel (1952) miden la información semántica de una teoría por lo que excluye. Su
**contenido** es la medida de los casos que descarta, y su cantidad de información es `−log` de la medida de los
casos que admite. BB los citan para el caso booleano (pp. 54 y 66–68) y piden que una función de las teorías sea
cóncava respecto al condicionamiento, a través de la doble diferencia (3.61).

**Enunciado.** Si `T ⊆ T′`, la doble diferencia del contenido es la medida de `¬Q ∩ (T′ \ T)`. Por lo tanto el
contenido es cóncavo (3.62), y su doble diferencia se anula cuando `T′ ∧ ¬Q ≤ T`, como notan BB
(`CBH.dd_content_eq_zero`). El logaritmo de la medida también es cóncavo.

```lean
theorem CBH.dd_content (p : Ω → ℝ) {Q T T' : Set Ω} (h : T ⊆ T') :
    dd (fun S => -content p S) Q T T' = m p (Qᶜ ∩ (T' \ T))
```

```lean
theorem CBH.dd_log_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {Q T T' : Set Ω} (h : T ⊆ T')
    (hT : 0 < m p T) : 0 ≤ dd (fun S => log (m p S)) Q T T'
```

**Una imprecisión de BB: la concavidad estricta.** BB toman el logaritmo «para obtener una función estrictamente
cóncava» (pp. 67 y 130), y la distancia semántica de la p. 77 lo supone. Ninguna función de las teorías es
estrictamente cóncava en cuanto `¬P` tiene dos puntos. Si `¬Q ≤ T ≤ T′`, condicionar por `Q` no cambia ni `T` ni
`T′`, y la doble diferencia de cualquier función es 0 (`CBH.dd_of_compl_subset`).

```lean
theorem CBH.not_strictConcave {P : Set Ω} {a b : Ω} (ha : a ∉ P) (hb : b ∉ P) (hab : a ≠ b)
    (ψ : Set Ω → ℝ) : ¬ StrictConcave P ψ
```

**Carnap y Bar-Hillel se encuentran con Shannon.** Promediada sobre las muestras, la información de Carnap y
Bar-Hillel de la teoría que expresa un punto, `−log` de la medida de su estado, es la entropía de Shannon de sus
estados. Por lo tanto crece hacia arriba (`mean_info_monotone`).

```lean
theorem mean_info_eq_entropy (p : Ω → ℝ) (y : X G) :
    ∑ ω, p ω * -log (CBH.m p (state N y ω)) = Hs p (states N y)
```

> **Lo que NO dice.** `StrictConcave` es la lectura más generosa de la definición de BB: pide `Q ≠ ⊤` y `T ⊂ T′`
> estricto. Leída al pie de la letra, falla ya en `T = T′` o en `Q = ⊤`. El teorema no dice que la distancia
> semántica de la p. 77 no sirva; dice que necesita otra hipótesis.

**Ejercicio estrella.** El contraejemplo del recíproco sin soporte completo.

---

## Sesión 8. Simetría

Un grupo `K` actúa en las muestras y en las actividades (BB escriben `Gₐ`).

### 8.1 Los conjuntos invariantes

**Enunciado.** Los subconjuntos `K`-invariantes forman un álgebra booleana; sus átomos son las órbitas.

```lean
theorem isAtom_iff (S : invariantSets K α) : IsAtom S ↔ ∃ x, (S : Set α) = orbit K x
```

### 8.2 Parámetros = órbitas; equivariante = convolución

**Enunciado.** Los pesos de una capa lineal `K`-equivariante `R^α → R^β` son las funciones en las órbitas de `K`
en `β × α`, así que el número de parámetros libres es el número de órbitas. Para las traslaciones de un grupo
`A`, las capas equivariantes son exactamente las convoluciones.

```lean
theorem finrank_invWeights {F : Type*} [Field F] [Finite α] [Finite β] :
    Module.finrank F (invWeights (K := K) (α := α) (β := β) (R := F)) =
      Nat.card (orbitRel.Quotient K (β × α))
```

```lean
theorem translation_invariant_iff_conv {A S : Type*} [AddGroup A] (W : A → A → S) :
    (∀ t y x, W (t + y) (t + x) = W y x) ↔ ∃ k : A → S, ∀ y x, W y x = k (-x + y)
```

> **Lo que NO dice.** Nada nuevo para el aprendizaje automático: son las versiones finitas de dos resultados
> conocidos, los pesos compartidos por órbitas (Ravanbakhsh, Schneider y Póczos, 2017) y «equivariante es
> convolución» (Kondor y Trivedi, 2018, para grupos compactos). Aquí están demostrados en Lean, en el mismo marco que
> la lógica y la información.

### 8.3 Redes equivariantes

**Enunciado.** En una red equivariante, correr `k • ω` es aplicar `k` a la corrida de `ω`, y lo que decide un
punto es estable bajo la simetría. Si además lo que ve `y` es invariante (por ejemplo, tras un *pooling* global),
toda proposición que `y` decide es un conjunto invariante.

```lean
theorem run_smul (k : K) (ω : Ω) (b : G.V) :
    val (run N (k • ω)) b = k • val (run N ω) b
```

```lean
theorem decided_smul (k : K) {y : X G} {P : Set Ω} (hP : Decided N y P) :
    Decided N y (k • P)
```

```lean
theorem decided_invariant {K : Type*} [Group K] [MulAction K Ω] {y : X G}
    (hinv : ∀ (k : K) ω, obs N y (k • ω) = obs N y ω) {P : Set Ω} (hP : Decided N y P) :
    P ∈ Invariance.invariantSets K Ω
```

> **Lo que NO dice.** Sólo el caso de grupos, sobre datos. Las pilas de BB §2–3 están en la biblioteca `BB`, sin
> datos ([bb/cap2.md](bb/cap2.md)).

**Ejercicio estrella.** Los parámetros de una capa equivariante a rotaciones.

---

## Sesión 9. Aprender a decidir

### 9.1 El Lema 1.1 de BB

`lemma_1_1` y `backprop` (cuatro líneas cada uno). La derivada de la actividad de una capa `n` respecto a los pesos
de la capa `a` es una suma, sobre los caminos de `a` a `n`, de productos de jacobianos parciales (BB, ec. (1.10)).
Con una energía `F` se compone a la izquierda con `dF` (BB, (1.3)).

> **Lo que NO dice.** Es la derivada en modo directo, no el adjunto (el gradiente como VJP). El «Teorema 1.1» de BB
> («la retropropagación es un flujo de transformaciones naturales») no es un enunciado preciso en el artículo. La
> biblioteca `BB` demuestra una lectura (`BB.thm_1_1`): con el funcionamiento congelado mientras se da el paso, el
> paso de gradiente es una transformación natural de la pregavilla de los pesos ([bb/cap1.md](bb/cap1.md), §1.4).

### 9.2 Decidir como fórmula

**Intuición.** Para cada estado `c` de `y`, sea `m_c = #(P ∩ c) · #(¬P ∩ c)` (cero si y sólo si `c` no mezcla). El
átomo `m_c − 1/2` vale `−1/2` (verdadero) en un estado puro y al menos `1/2` (falso) en uno mezclado. La fórmula
`φ_y = ⋀_c (m_c − 1/2)` dice «ningún estado mezcla» (lógica cuantitativa de Flinkow et al.: más bajo es más
verdadero).

```lean
theorem decided_iff_semB [Nonempty Ω] (y : X G) (P : Set Ω) :
    Decided N y P ↔ QLL.semB (atoms N y P) (decidedFormula N y)
```

### 9.3 El teorema del signo

**Enunciado.** La pérdida es el valor suave de `φ_y` con dureza `p`. Si `p > 2 log |Ω|`, la pérdida es negativa si
y sólo si `y` decide `P`, en todo punto. En números: vale `log k / p − 1/2` si `y` decide, y al menos `1/2` si no,
donde `k` es el número de estados de `y`.

```lean
theorem decidedLoss_neg_iff_of_card [Nonempty Ω] {p : ℝ} (hp : 2 * Real.log (Fintype.card Ω) < p)
    (y : X G) (P : Set Ω) : decidedLoss N p y P < 0 ↔ Decided N y P
```

```lean
theorem half_le_decidedLoss [Nonempty Ω] {p : ℝ} (hp : 0 < p) {y : X G} {P : Set Ω}
    (h : ¬ Decided N y P) : 1 / 2 ≤ decidedLoss N p y P
```

### 9.4 La conjunción suave es un log-suma-exp plano

**Enunciado.** La conjunción suave de `k` átomos está a distancia a lo más `log k / p` de su máximo.

```lean
theorem abs_semP_andAll_sub_le {p : ℝ} (hp : 0 < p) [NeZero k] (y : Fin k → ℝ) :
    |semP p y andAll - semInf y andAll| ≤ log k / p
```

> **Lo que NO dice.** La cota no es nueva: es la cota de libro de texto `max ≤ LSE ≤ max + log n / p`.

### 9.5 Una pérdida que se puede entrenar

`network_loss_contDiff` (siete líneas): para capas `C^m`, un conjunto finito de datos, un punto `y` y puntajes
`C^m` en las actividades de `y` (por ejemplo `−β‖x − μ_c‖²`), la pérdida «`y` decide `P`» con estados suaves
(un softmax de los puntajes) es `C^m` en los pesos. En asignaciones duras, los átomos suaves son los átomos:

```lean
theorem softAtoms_hard (y : X G) (P : Set Ω) : softAtoms (hard N y) P = atoms N y P
```

> **Lo que NO dice.** Que entrenar baje la pérdida, ni que el softmax tienda a la asignación dura cuando los
> puntajes se afilan. Con ReLU, las capas sólo son continuas: `m = 0`, y la pérdida es continua, pero nada
> garantiza que sea diferenciable.

**Ejercicio estrella.** El umbral de `p` para una red concreta.

---

## Sesión 10. Lo que no sabemos

Problemas abiertos, que pueden ser proyectos para los participantes:

1. **La mitad difícil de Vigneaux**: que `H¹` esté generado por la entropía, en la estructura de información de una
   red.
2. **Ω infinito**: leyes continuas en lugar de muestras finitas.
3. **El entrenamiento**: que bajar la pérdida lleve a decidir, y la convergencia.
4. **Del softmax a la asignación dura**: que los átomos suaves tiendan a los duros cuando los puntajes se afilan.
5. **Las pilas de BB §2–3 sobre datos**, más allá de los grupos (en la biblioteca `BB` están sin datos).
6. **Transportar la lógica** de las pregavillas en X a `Sh(C, J)` por `cor_1`.
7. **El adjunto**: el gradiente como VJP, la retropropagación propiamente dicha.
8. **Otra pérdida**: `H(P ∣ estados suaves)`, suave en los pesos y nula si y sólo si `y` decide `P` (con soporte
   completo).
9. **El «Teorema 1.1» sin congelar**: un ejemplo en que el paso de gradiente, con las actividades recalculadas con
   todos los pesos, no es natural.

---

## El mapa: `Γ.topos_ia`

`Γ.topos_ia` (`ToposIA/Main.lean`) reúne 20 enunciados sobre **una misma** red `N : Net G Ω`, para cualquier
grafo, pesos y conjunto finito de datos. Es un mapa de los resultados anteriores, no un resultado aparte:

| Grupo | Cláusulas | Sesión |
|---|---|---|
| Topos | `cor_2`, `NetGeneration.J_eq_gen` | 3 |
| Funcionamiento | `section_input_unique` | 4 |
| Datos | `obs_comp`, `states_layer` | 4–5 |
| Pegado | `states_tang`, `tang_to_star_injective` | 4–5 |
| Lógica interna | `exists_mixed_eq_undecided`, `forces_not_mixed_iff` | 6 |
| Lógica e información | `decided_mono`, `entropy_monotone`, `mutualInfo_monotone`, `mutualInfo_of_decided`, `decided_iff_mutualInfo` | 5, 7 |
| Aprendizaje | `decided_iff_semB`, `decidedLoss_neg_iff_of_card`, `softAtoms_hard` | 9 |
| Funcionamiento semántico (BB §2.3 y §3) | `theory_coherent`, `mean_info_eq_entropy`, `travels_iff` | 5, 7 |

Los ejemplos `xn` y `tn` muestran que los enunciados no son vacíos y que los huecos son reales.

## Referencias

* J.-C. Belfiore y D. Bennequin, *Topos and Stacks of Deep Neural Networks*, arXiv:2106.14587v3 (2022).
* R. Carnap y Y. Bar-Hillel, *An Outline of a Theory of Semantic Information*, Technical Report 247, Research
  Laboratory of Electronics, MIT (1952).
* O. Caramello y L. Lafforgue, *Engendrement de topologies de Grothendieck, démontrabilité et opérations sur les
  sous-topos*, arXiv:2508.21134.
* P. Baudot y D. Bennequin, *The Homological Nature of Entropy*, Entropy 17 (2015) 3253–3318,
  doi:10.3390/e17053253.
* J. P. Vigneaux, *Information structures and their cohomology*, Theory Appl. Categ. 35 (2020).
* T. Flinkow, E. Komendantskaya, M. Capucci y R. Monahan, *Quantitative Linear Logic for Neuro-Symbolic Learning
  and Verification*, arXiv:2605.13845v2.
* P. L. Williams y R. D. Beer, *Nonnegative decomposition of multivariate information*, arXiv:1004.2515 (2010).
* X. Caicedo, *Lógica de los haces de estructuras* (1995).
* C. E. Shannon, *Communication theory of secrecy systems*, Bell System Technical Journal 28 (1949) 656–715.
* G. Alain y Y. Bengio, *Understanding intermediate layers using linear classifier probes*, arXiv:1610.01644 (2016).
* Y. Belinkov, *Probing classifiers: promises, shortcomings, and advances*, Computational Linguistics 48 (2022).
* T. Pimentel, J. Valvoda, R. H. Maudslay, R. Zmigrod, A. Williams y R. Cotterell, *Information-theoretic probing for
  linguistic structure*, ACL 2020, pp. 4609–4622.
* Y. Xu, S. Zhao, J. Song, R. Stewart y S. Ermon, *A theory of usable information under computational constraints*,
  ICLR 2020, arXiv:2002.10689.
* N. Tishby y N. Zaslavsky, *Deep learning and the information bottleneck principle*, arXiv:1503.02406 (2015).
* R. Shwartz-Ziv y N. Tishby, *Opening the black box of deep neural networks via information*, arXiv:1703.00810
  (2017).
* A. M. Saxe et al., *On the information bottleneck theory of deep learning*, ICLR 2018; J. Stat. Mech. (2019)
  124020.
* Z. Goldfeld et al., *Estimating information flow in deep neural networks*, ICML 2019, PMLR 97, pp. 2299–2308.
* S. Ravanbakhsh, J. Schneider y B. Póczos, *Equivariance through parameter-sharing*, ICML 2017, PMLR 70,
  pp. 2892–2901.
* R. Kondor y S. Trivedi, *On the generalization of equivariance and convolution in neural networks to the action of
  compact groups*, ICML 2018, arXiv:1802.03690.

Lecturas en español: ver [NOTACION.md](NOTACION.md#lecturas-en-español).
