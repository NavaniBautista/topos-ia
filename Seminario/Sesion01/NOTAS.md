# Sesión 1. ¿Qué sabe cada capa?

*Una red con ruido, todavía sin topos.* 90 minutos.

**Objetivo.** Al terminar, cada participante sabe calcular los estados de cada capa de una red pequeña y decir qué
proposiciones decide, a mano y en Lean. También sabe explicar por qué la fusión de una red puede destruir lo que sus
entradas sabían juntas.

**Antes de la sesión.**

* Instalar Lean y la biblioteca: [docs/INSTALAR.md](../../docs/INSTALAR.md).
* Leer Belfiore–Bennequin (BB), §1.1–1.2: la red como grafo, las capas y el paso hacia adelante.

**Material.**

| Archivo | Para qué |
|---|---|
| `NOTAS.md` | estas notas |
| `Demo.lean` | Lean en vivo, de arriba abajo |
| `Ejercicios.lean` | ocho ejercicios con `sorry` |
| `Soluciones.lean` | sus soluciones, con los mismos enunciados |
| `laboratorio.py` | el laboratorio en Python: `python3 Seminario/Sesion01/laboratorio.py` |

**Plan.**

| Minutos | Qué | Dónde |
|---|---|---|
| 0–10 | La pregunta: ¿qué sabe una capa? | §1 |
| 10–25 | La red `xn`: muestras y actividades | §2; `Demo.lean` §1 |
| 25–45 | Estados y decidir; la tabla a mano | §3 |
| 45–60 | La tang decide todo, la fusión destruye, la sinergia | §4 |
| 60–80 | En parejas: ejercicios de Lean o laboratorio de Python | §5, §6 |
| 80–90 | Lo que no hay que decir; discusión | §7, §8 |

---

## 1. La pregunta

Una red ya entrenada recibe una entrada y la transforma capa por capa. ¿Qué **sabe** cada capa de la entrada? En
aprendizaje automático se suele responder entrenando un clasificador sobre las actividades de la capa (una
«sonda»). Aquí la respuesta es exacta, y de todo o nada:

> **una capa decide una proposición `P` sobre los datos cuando `P` es función de lo que la capa ve.**

En probabilidad se dice que `P` es **medible** respecto a la capa. No tiene que ver con computabilidad: la capa no
«calcula» `P`, sólo tiene la información para separarla.

Hoy trabajamos con una red de cuatro capas y cuatro muestras, donde todo se calcula a mano. El topos aparece en las
sesiones 2 y 3; hoy sólo hace falta la idea de que hay un punto «antes de la fusión», la tang.

## 2. La red `xn`

![La red xn: las entradas 0 (dato) y 1 (ruido); la capa 2 calcula d xor n; la capa 3 copia d](../../docs/figuras/xn_red.svg)

La red tiene dos entradas: un bit de **dato** `d` en la capa 0 y un bit de **ruido** `n` en la capa 1. La capa 2
calcula `d xor n`; como recibe de dos capas, es una **fusión** (capa convergente) con **puntas** 0 y 1. La capa 3
copia `d`. En Lean, la red se da por su lista de aristas:

```lean
abbrev xn : Γ := ofEdges 4 [(0, 2), (1, 2), (0, 3)] (by decide)
```

Una **muestra** es el par `ω = (d, n)`, así que el espacio de muestras `Ω = Bool × Bool` tiene cuatro elementos. La
red con sus datos reúne los cinco campos de `Net`: las actividades son bits (`Bool`), no hay pesos (`Unit`), las
funciones de las capas son `f` y las entradas de cada muestra son `ε`.

```lean
abbrev net : Net xn (Bool × Bool) := ⟨fun _ => Bool, fun _ => Unit, f, fun _ => (), ε⟩
```

**El ruido es una entrada más.** Una red estocástica es una red determinista con algunas entradas aleatorias. Así
la teoría sólo necesita redes deterministas.

**Las actividades.** Correr la red en una muestra da la actividad de cada capa. En `Demo.lean` el paso hacia
adelante está escrito a mano, y un teorema dice que es el de la biblioteca:

```lean
def pasoAMano (ω : Bool × Bool) : Fin 4 → Bool := ![ω.1, ω.2, xor ω.1 ω.2, ω.1]
```

```lean
theorem run_eq_pasoAMano (ω : Bool × Bool) (b : Fin 4) : val (run net ω) b = pasoAMano ω b
```

Con `1` = verdadero y `0` = falso, la tabla que imprime el `#eval` de `Demo.lean` es:

| Capa | (0,0) | (0,1) | (1,0) | (1,1) |
|---|---|---|---|---|
| 0 (dato) | 0 | 0 | 1 | 1 |
| 1 (ruido) | 0 | 1 | 0 | 1 |
| 2 (`d xor n`) | 0 | 1 | 1 | 0 |
| 3 (copia) | 0 | 0 | 1 | 1 |

## 3. Estados y decidir

**Tres definiciones.**

* **Lo que ve** un punto `y` de una muestra `ω` es su observable, `obs N y ω`: las actividades de las capas debajo de
  `y` cuando la red corre en `ω`. En una capa, basta su propia actividad (resultado 2).
* Los **estados** de `y` son las clases de muestras que `y` no distingue: una partición de Ω.
* `y` **decide** `P` cuando ningún estado mezcla muestras de `P` y de `¬P`.

```lean
def states (y : X G) : Setoid Ω := Setoid.ker (obs N y)
```

```lean
def Decided (y : X G) (P : Set Ω) : Prop := Graded.mixed (obs N y) P = ∅
```

`Graded.mixed (obs N y) P` es el conjunto de los estados que contienen muestras de `P` y de `¬P`. El nombre
`Decided` viene del paso de negación en la demostración del Lema 3.2 de BB (sesión 5).

### Resultado 1. Decidir es separar

**Intuición.** Si dos muestras quedan a distintos lados de `P`, el punto `y` tiene que verlas distintas.

**Enunciado.** `y` decide `P` si y sólo si, para cualesquiera `ω ∈ P` y `ω' ∉ P`, lo que `y` ve de `ω` es distinto
de lo que ve de `ω'`.

```lean
theorem decided_iff_separates (y : X G) (P : Set Ω) :
    Decided N y P ↔ ∀ ω ω', ω ∈ P → ω' ∉ P → obs N y ω ≠ obs N y ω'
```

> **Lo que NO dice.** Nada sobre cómo calcular `P` a partir de lo que ve `y`, ni sobre si ese cálculo es fácil. Sólo
> dice que la información está ahí.

### Resultado 2. En una capa, decidir es que la actividad separe

**Intuición.** Lo que ve una capa de una muestra se reduce a su propia actividad (sesión 4: el estado de una capa es
su actividad). Entonces basta comparar actividades.

**Enunciado.** La capa `b` decide `P` si y sólo si dos muestras a distintos lados de `P` producen actividades
distintas en `b`.

```lean
theorem decided_layer_iff {G : Γ} {Ω : Type*} (N : Net G Ω) (b : G.V) (P : Set Ω) :
    Decided N (lpt b) P ↔ ∀ ω ω', ω ∈ P → ω' ∉ P → val (run N ω) b ≠ val (run N ω') b
```

Este lema no está en la biblioteca: es un lema del seminario, demostrado en `Demo.lean` a partir del resultado 1 y
de `states_layer`. Es la herramienta de los ejercicios.

> **Lo que NO dice.** Vale para las capas, no para la tang: lo que ve la tang es el par de actividades de sus
> puntas, no una sola actividad. Para un punto cualquiera se usa el resultado 1.

### La tabla a mano

Sea `P` = «el dato es verdadero» y `Q` = «`d xor n` es verdadero»:

```lean
def P : Set (Bool × Bool) := {ω | ω.1 = true}
```

```lean
def Q : Set (Bool × Bool) := {ω | xor ω.1 ω.2 = true}
```

**Ejercicio en el pizarrón.** Con la tabla de actividades de la §2, llena esta tabla: los estados de cada capa y si
decide `P` y `Q`. La solución está en el apéndice.

| Punto | Estados | ¿Decide `P`? | ¿Decide `Q`? |
|---|---|---|---|
| 0 | | | |
| 1 | | | |
| 2 | | | |
| 3 | | | |

Un caso resuelto: la capa 2 tiene los estados `{(0,0), (1,1)}` y `{(0,1), (1,0)}`. El primero contiene `(1,1) ∈ P`
y `(0,0) ∉ P`, así que la capa 2 **no** decide `P`. En cambio, `Q` vale 0 en el primer estado y 1 en el segundo:
la capa 2 **sí** decide `Q`.

## 4. La tang

Antes de la fusión hay un punto que ve las dos puntas juntas: la **tang** de la capa 2. La sesión 2 la construye
como un punto nuevo del sitio. Hoy basta saber dos cosas:

* lo que ve la tang de una muestra es el par de actividades de sus puntas, aquí `(d, n)`;
* en el orden del sitio, la tang queda **arriba** de sus puntas 0 y 1 y de la capa 2, y la capa 3 queda debajo de
  la 0. Una flecha del dibujo baja de un punto a otro cuando el de abajo se calcula a partir del de arriba.

![El poset X de xn: P lo deciden la tang, 0 y 3; Q lo deciden la tang y 2](../../docs/figuras/xn_X.svg)

### Resultado 3. La tang decide todo

**Intuición.** La tang ve las dos entradas, así que distingue las cuatro muestras.

**Enunciado.** La tang de la capa 2 decide toda proposición `Q ⊆ Ω`.

```lean
theorem decided_tang (Q : Set (Bool × Bool)) :
    Decided net (tang conv_two) Q
```

> **Lo que NO dice.** No es una propiedad de la función de fusión: con `and` en lugar de `xor` la tang decide lo
> mismo (laboratorio, experimento 3). Decide todo porque sus puntas son las dos entradas. En otra red, una tang
> decide lo que sus puntas deciden juntas (sesión 5).

### Resultado 4. La fusión no decide el dato

**Intuición.** Con el ruido uniforme, `d xor n` es un **cifrado de un solo uso**: ver `d xor n` no dice nada de `d`.

**Enunciado.** La capa del dato y la tang deciden `P`; la capa 2 no.

```lean
theorem nonvacuous :
    Decided net (lpt 0) P ∧ ¬ Decided net (lpt 2) P ∧ Decided net (tang conv_two) P
```

> **Lo que NO dice.** No dice que la información «se pierda y luego se recupere». La capa 0 y la capa 2 son
> incomparables, y la tang está arriba de las dos. Lo que pasa es que **la función de fusión destruye lo que la tang
> sabía**.

### Resultado 5. En números

**Intuición.** Con la ley uniforme, la información sobre el dato es `log 2` nats, es decir, un bit, donde se ve el
dato, y `0` en la fusión.

**Enunciado.** Sea `I(y ; P)` la información mutua entre los estados de `y` y la etiqueta de `P`, con la ley
uniforme en las cuatro muestras. Entonces la capa 2 está debajo de la tang, `I(0 ; P) = I(tang ; P) = log 2` e
`I(2 ; P) = 0`.

```lean
abbrev info (y : X xn) : ℝ := mutualInfo unif (states net y) (labelOf P)
```

```lean
theorem merge_destroys_information : lpt (G := xn) 2 ≤ tang conv_two ∧ info (lpt 0) = log 2 ∧
    info (tang conv_two) = log 2 ∧ info (lpt 2) = 0 ∧ 0 < log (2 : ℝ)
```

> **Lo que NO dice.** Habla sólo de la ley uniforme. Con un ruido sesgado, `d xor n` deja pasar información sobre
> `d` (laboratorio, experimento 2: `0.1308` nats con `P(n = 1) = 1/4`). Eso lo calcula el laboratorio; no está en
> Lean.

### Resultado 6. Sinergia

**Intuición.** «`d xor n` es verdadero» es una propiedad del par: ninguna entrada sola la sabe.

**Enunciado.** Ni la capa 0 ni la capa 1 deciden `Q`, y la tang sí.

```lean
theorem synergy :
    ¬ Decided net (lpt 0) Q ∧ ¬ Decided net (lpt 1) Q ∧ Decided net (tang conv_two) Q
```

> **Lo que NO dice.** No es un fenómeno nuevo: es el ejemplo canónico de **sinergia** en la descomposición de la
> información de Williams y Beer (2010).

## 5. Ejercicios de Lean

Abre `Seminario/Sesion01/Ejercicios.lean`. Cada `sorry` es un ejercicio; las herramientas son el lema de la capa
(resultado 2), los lemas `run_0`, `run_1`, `run_2` y `run_3` (la actividad de cada capa), `states_layer`,
`decided_mono` y `lpt_le_tang`.

| # | Enunciado | Dificultad |
|---|---|---|
| 1 | la actividad de la fusión en la muestra `(1, 1)` es 0 | calentamiento |
| 2a, 2b | qué muestras comparten estado en la capa 2 | calentamiento |
| 3 | el ruido no decide el dato | fácil |
| 4 | la copia decide el dato | fácil |
| 5 | la fusión decide `Q` | fácil |
| 6 | la tang decide `Q`, del ejercicio 5 y de que decidir sube | media |
| 7 | la copia y el dato tienen los mismos estados | reto |

Las soluciones están en `Soluciones.lean`. La verificación del repositorio comprueba que sus enunciados sean los de
los ejercicios.

## 6. Laboratorio en Python

```sh
python3 Seminario/Sesion01/laboratorio.py
```

El laboratorio usa `scripts/fork.py`, que construye el sitio desde cero, sin compartir código con Lean. Imprime, para
cada punto, sus estados, si decide `P` y `Q`, y su información sobre cada una. Hay cuatro experimentos:

1. **La red `xn` con la ley uniforme.** Son los teoremas de esta sesión. Con `--check`, el laboratorio comprueba
   que sus cálculos coinciden con ellos, y la verificación del repositorio lo corre.
2. **Ruido sesgado**, `P(n = 1) = 1/4`. Las decisiones no cambian, pero la capa 2 tiene ahora `0.1308` nats de
   información sobre el dato, sin decidirlo.
3. **La fusión `and`.** La capa 2 tiene los estados `{(1,1)}` y el resto. No decide ni `P` ni `Q`, pero tiene
   `0.2158` nats sobre cada una.
4. **Sin ruido** (sólo las muestras con `n = 0`). Todas las capas que no son constantes deciden `P`.

Para experimentar, cambia la ley, la función de fusión o la lista de muestras en el archivo.

## 7. Lo que no hay que decir

Estas frases suenan bien y son falsas o engañosas. La auditoría del proyecto las encontró
([docs/historia/AUDITORIA_FINAL.md](../../docs/historia/AUDITORIA_FINAL.md)).

| No decir | Por qué | Decir en cambio |
|---|---|---|
| «La información del dato se pierde en la fusión y se recupera en la tang.» | La tang está **arriba** de la fusión: no viene después. Nada se recupera (H-02). | «La función de fusión destruye lo que sus entradas sabían juntas.» |
| «La información pasa de `log 2` a `0` y vuelve a `log 2` a lo largo de la red.» | Leído como una secuencia, contradice que la información sólo crece hacia arriba (sesión 7; H-02). | «`log 2` en el dato y en la tang; `0` en la fusión, que está debajo de la tang.» |
| «La tang descubre el dato.» | En `xn` decide todo de manera trivial: sus puntas son las dos entradas (H-02). | «La tang ve el par completo.» |
| «La capa 2 no decide `P` porque `P` no es computable desde ella.» | Decidir es medibilidad, no computabilidad (H-14). | «`P` no es función de lo que ve la capa 2.» |
| «La sinergia del xor es un hallazgo de este marco.» | Es el ejemplo canónico de Williams y Beer (2010) (H-13). | «Es la sinergia de Williams y Beer, vista en el sitio.» |
| «Esto describe lo que saben las capas de una red real.» | Con capas inyectivas y sin ruido, cada capa distingue todas las muestras y todo se decide (experimento 4; H-10). | «La teoría muerde cuando hay ruido o cuantización.» |

## 8. Preguntas de discusión

1. La capa 2 **calcula** `d xor n` y no **decide** `d`. ¿Qué diferencia hay entre calcular algo y saber algo?
2. ¿Por qué la tang decide todo en `xn`? Inventa una red en la que la tang de una fusión no decida todo. (Pista: una
   capa que pierda información entre una entrada y la fusión.)
3. En el experimento 2, la capa 2 tiene información sobre `d` y no lo decide. ¿Es «decidir» demasiado exigente? ¿Qué
   se gana con una noción de todo o nada? (La sesión 7 demuestra que decidir es tener información **completa**.)
4. Con la fusión `and` (experimento 3), ¿qué proposiciones decide la capa 2? ¿Cuántas son, y qué estructura forman?
   (Sesión 5: siempre forman un álgebra booleana.)
5. Sin ruido todo se decide (experimento 4). ¿Qué papel juega el ruido en esta teoría? ¿Qué haría el papel del
   ruido en una red con actividades reales?

## 9. Para la próxima sesión

* Leer BB §1.3–1.5: los *forks*, la categoría `C` y el poset X.
* Dibujar a mano el grafo con forks del bloque residual `res`: `0 → 1 → 2 → 3`, con el atajo `1 → 3`.

---

## Apéndice: la tabla resuelta

Es la salida del laboratorio con la ley uniforme. La tang aparece como `A₂`.

| Punto | Estados | ¿Decide `P`? | ¿Decide `Q`? |
|---|---|---|---|
| `A₂` | `{(0,0)}`, `{(0,1)}`, `{(1,0)}`, `{(1,1)}` | ✓ | ✓ |
| 0 | `{(0,0), (0,1)}`, `{(1,0), (1,1)}` | ✓ | ✗ |
| 1 | `{(0,0), (1,0)}`, `{(0,1), (1,1)}` | ✗ | ✗ |
| 2 | `{(0,0), (1,1)}`, `{(0,1), (1,0)}` | ✗ | ✓ |
| 3 | `{(0,0), (0,1)}`, `{(1,0), (1,1)}` | ✓ | ✗ |
