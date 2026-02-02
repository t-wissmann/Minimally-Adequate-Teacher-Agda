{-# OPTIONS --safe #-}

import Apartness
import Auxiliary-Definitions
import Finite
import Partial-Map
import ListBisect
import Teacher-Implementation
import Utils

import Mealy
import Moore

-- General definitions of a learning game, learners, and teachers:
import Game-Basics
import Game-Definitions

-- The main theorem for verifying the run-time bound and thus also
-- the correctness of a learning algorithm.
import Learner-Correctness

-- the learning types and algorithms for the number guessing game:
import NatLearning
-- sufficient criteria for learner correctness:
import NatLearnerCorrectness
import NatExamples.LinearLearner
import NatExamples.LogLearner
import NatExamples.AdversarialTeacher
import NatExamples.SimpleTeacher
import NatExamples.GuessingLearner

-- generalizing the definition of games

import Learner.Enumerator
import Learner.Observer
import Learner.L-Star
-- import Learner.L-Sharp -- does not compile at the moment
import ByForgetful

